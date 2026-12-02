/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082P05U : Rat := ((239237682352494194533 : Rat) / 156292496729912022500)
def q11EdgeS000G021082P05LogArgument : Rat := ((57269490079475980472605204691468447088089 : Rat) / 24427344534069560246637880590040506250000)
def q11EdgeS000G021082P05AtanArgument : Rat := ((239237682352494194533 : Rat) / 5900967893750000000)
theorem q11EdgeS000G021082P05U_exact : q11EdgeS000G021082X - pinnedEdge 5 = q11EdgeS000G021082P05U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (28 : Int) * 312584993459824045000) * (156292496729912022500 : Int) = (239237682352494194533 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 5) = N3.frac (239237682352494194533) (156292496729912022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P05U = N3.frac (239237682352494194533) (156292496729912022500) := rfl
  have hInt9 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239237682352494194533 : Int) * 156292496729912022500 = (239237682352494194533 : Int) * 156292496729912022500 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 5) = q11EdgeS000G021082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P05LogArgument_exact : q11EdgeS000G021082P05U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P05LogArgument := by
  have hBridge1 : q11EdgeS000G021082P05U = N3.frac (239237682352494194533) (156292496729912022500) := rfl
  have hInt2 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239237682352494194533 : Int) * (239237682352494194533 : Int) * (24427344534069560246637880590040506250000 : Int) = (57234668657392912161316142191468447088089 : Int) * 156292496729912022500 * 156292496729912022500 := rfl
  have hBridge6 : (q11EdgeS000G021082P05U * q11EdgeS000G021082P05U) = N3.frac (57234668657392912161316142191468447088089) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05U ^ 2) = (q11EdgeS000G021082P05U * q11EdgeS000G021082P05U) := pow_two q11EdgeS000G021082P05U
  have hBridge8 : (q11EdgeS000G021082P05U ^ 2) = N3.frac (57234668657392912161316142191468447088089) (24427344534069560246637880590040506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57234668657392912161316142191468447088089 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 24427344534069560246637880590040506250000) * (24427344534069560246637880590040506250000 : Int) = (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P05U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P05LogArgument = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := rfl
  have hInt23 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 = (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 := rfl
  have hBridge26 : ((q11EdgeS000G021082P05U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P05AtanArgument_exact : q11EdgeS000G021082P05U / q11EdgeS000G021082Y = q11EdgeS000G021082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P05U = N3.frac (239237682352494194533) (156292496729912022500) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239237682352494194533 : Int) * 62516998691964809 * (5900967893750000000 : Int) = (239237682352494194533 : Int) * 156292496729912022500 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P05U / q11EdgeS000G021082Y) = N3.frac (239237682352494194533) (5900967893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P05AtanArgument = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hInt10 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239237682352494194533 : Int) * 5900967893750000000 = (239237682352494194533 : Int) * 5900967893750000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P05U / q11EdgeS000G021082Y) = q11EdgeS000G021082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P05LogK : Int := 1
def q11EdgeS000G021082P05LogDown : Rat := ((1288893071683 : Rat) / 1099511627776)
def q11EdgeS000G021082P05LogUp : Rat := ((322223267921 : Rat) / 274877906944)
def q11EdgeS000G021082P05LogY : Rat := ((189381443907 : Rat) / 2388404699459)
theorem q11EdgeS000G021082P05LogK_exact : logRed q11EdgeS000G021082P05LogArgument = q11EdgeS000G021082P05LogK := by
  have hBridge1 : q11EdgeS000G021082P05LogArgument = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := rfl
  have hInt2 : (24427344534069560246637880590040506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3198016465147633920569976812047241924809 : Int) * 57269490079475980472605204691468447088089 + (-7497694723604937956973954823932799848406 : Int) * 24427344534069560246637880590040506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P05LogArgument.num = (57269490079475980472605204691468447088089 : Int) ∧ q11EdgeS000G021082P05LogArgument.den = (24427344534069560246637880590040506250000 : Nat) := N3.canonical hInt2 (3198016465147633920569976812047241924809) (-7497694723604937956973954823932799848406) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57269490079475980472605204691468447088089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57269490079475980472605204691468447088089 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57269490079475980472605204691468447088089 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24427344534069560246637880590040506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24427344534069560246637880590040506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24427344534069560246637880590040506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48854689068139120493275761180081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57269490079475980472605204691468447088089 : Int) * 1 * (48854689068139120493275761180081012500000 : Int) = (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P05LogArgument / pow2z (1 : Int)) = N3.frac (57269490079475980472605204691468447088089) (48854689068139120493275761180081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48854689068139120493275761180081012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48854689068139120493275761180081012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57269490079475980472605204691468447088089 : Int) * 3 ≤ (4 : Int) * 48854689068139120493275761180081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23610286034128540555287430645918708735733 rfl
  have hBridge42 : (q11EdgeS000G021082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48854689068139120493275761180081012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48854689068139120493275761180081012499999 rfl
  have hInt45 : (2 : Int) * 48854689068139120493275761180081012500000 ≤ (57269490079475980472605204691468447088089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74099092102149700431264091714243316264267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G021082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57269490079475980472605204691468447088089 : Int) - (Nat.log2 24427344534069560246637880590040506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G021082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G021082P05LogDown_exact : rdn (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK) = q11EdgeS000G021082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogArgument = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := rfl
  have hInt10 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48854689068139120493275761180081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57269490079475980472605204691468447088089 : Int) * 1 * (48854689068139120493275761180081012500000 : Int) = (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK) = N3.frac (57269490079475980472605204691468447088089) (48854689068139120493275761180081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48854689068139120493275761180081012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288893071683 : Int) * 48854689068139120493275761180081012500000 ≤ (57269490079475980472605204691468447088089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34406997171488411561599001657944613660064 rfl
  have hInt18 : (57269490079475980472605204691468447088089 : Int) * 1099511627776 < ((1288893071683 : Int)+1) * 48854689068139120493275761180081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14447691896650708931676759522136398839935 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK)) = N3.frac (1288893071683) 1099511627776 := root129_rdn_cert (1288893071683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P05LogDown = N3.frac (1288893071683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288893071683 : Int) * 1099511627776 = (1288893071683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK)) = q11EdgeS000G021082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P05LogUp_exact : rup (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK) = q11EdgeS000G021082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G021082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogArgument = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := rfl
  have hInt10 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48854689068139120493275761180081012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57269490079475980472605204691468447088089 : Int) * 1 * (48854689068139120493275761180081012500000 : Int) = (57269490079475980472605204691468447088089 : Int) * 24427344534069560246637880590040506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK) = N3.frac (57269490079475980472605204691468447088089) (48854689068139120493275761180081012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48854689068139120493275761180081012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288893071684 : Int)-1) * 48854689068139120493275761180081012500000 < (57269490079475980472605204691468447088089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34406997171488411561599001657944613660063 rfl
  have hInt18 : (57269490079475980472605204691468447088089 : Int) * 1099511627776 ≤ (1288893071684 : Int) * 48854689068139120493275761180081012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14447691896650708931676759522136398839936 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK)) = N3.frac (1288893071684) 1099511627776 := root129_rup_cert (1288893071684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P05LogUp = N3.frac (322223267921) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288893071684 : Int) * 274877906944 = (322223267921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P05LogArgument / pow2z q11EdgeS000G021082P05LogK)) = q11EdgeS000G021082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P05LogY_exact : logCoordinate q11EdgeS000G021082P05LogDown = q11EdgeS000G021082P05LogY := by
  have hBridge1 : q11EdgeS000G021082P05LogDown = N3.frac (1288893071683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288893071683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189381443907 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P05LogDown - (1 : Rat)) = N3.frac (189381443907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288893071683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388404699459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P05LogDown + (1 : Rat)) = N3.frac (2388404699459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189381443907 : Int) * 1099511627776 * (2388404699459 : Int) = (189381443907 : Int) * 1099511627776 * (2388404699459 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P05LogDown - (1 : Rat)) / (q11EdgeS000G021082P05LogDown + (1 : Rat))) = N3.frac (189381443907) (2388404699459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P05LogDown = ((q11EdgeS000G021082P05LogDown - (1 : Rat)) / (q11EdgeS000G021082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P05LogDown = N3.frac (189381443907) (2388404699459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt23 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189381443907 : Int) * 2388404699459 = (189381443907 : Int) * 2388404699459 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P05LogDown = q11EdgeS000G021082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P05LogH0 : Rat := ((2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972 : Rat) / 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385)
def q11EdgeS000G021082P05LogH1 : Rat := ((409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089 : Rat) / 1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755)
def q11EdgeS000G021082P05LogH2 : Rat := ((14357993976518494386345807265503199416685488143792870389321793419720490337632 : Rat) / 71467440984903114253217649110166100533777295436718534432858301176764389037785)
def q11EdgeS000G021082P05LogH3 : Rat := ((359711048003205552414636019686746323031688268261735 : Rat) / 2505661461329143502375218218626774482725931347317597)
def q11EdgeS000G021082P05LogH4 : Rat := ((63072035074042898950641332 : Rat) / 564743223831385775374375419)
def q11EdgeS000G021082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P05LogP1 : Rat := ((35865331296300187424649 : Rat) / 5704477008397836114892681)
def q11EdgeS000G021082P05LogP2 : Rat := ((1286321988993369682487948955520125399052773201 : Rat) / 32541057939339526004872963878269798476960147367761)
def q11EdgeS000G021082P05LogP3 : Rat := ((46134364288963006894977917786188917664427671337246583907249674031449 : Rat) / 185629716843904192865500387299132728659161806329139050474956626433154257241)
def q11EdgeS000G021082P05LogP4 : Rat := ((1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401 : Rat) / 1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121)
def q11EdgeS000G021082P05LogP5 : Rat := ((59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249 : Rat) / 6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401)
def q11EdgeS000G021082P05LogP6 : Rat := ((2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601 : Rat) / 34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081)
theorem q11EdgeS000G021082P05LogH6_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 6 0 = q11EdgeS000G021082P05LogH6 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P05LogH5_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 5 1 = q11EdgeS000G021082P05LogH5 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5704477008397836114892681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH6)) = q11EdgeS000G021082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 5 0 q11EdgeS000G021082P05LogH6 q11EdgeS000G021082P05LogH5 q11EdgeS000G021082P05LogH6_exact hBridge32
theorem q11EdgeS000G021082P05LogH4_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 4 2 = q11EdgeS000G021082P05LogH4 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH4 = N3.frac (63072035074042898950641332) (564743223831385775374375419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62749247092376197263819491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (1 : Int) * (62749247092376197263819491 : Int) = (35865331296300187424649 : Int) * 5704477008397836114892681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH5) = N3.frac (35865331296300187424649) (62749247092376197263819491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62749247092376197263819491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564743223831385775374375419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62749247092376197263819491 + (35865331296300187424649 : Int) * 9) * (564743223831385775374375419 : Int) = (63072035074042898950641332 : Int) * 9 * 62749247092376197263819491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH5)) = N3.frac (63072035074042898950641332) (564743223831385775374375419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564743223831385775374375419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564743223831385775374375419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63072035074042898950641332 : Int) * 564743223831385775374375419 = (63072035074042898950641332 : Int) * 564743223831385775374375419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH5)) = q11EdgeS000G021082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 4 1 q11EdgeS000G021082P05LogH5 q11EdgeS000G021082P05LogH4 q11EdgeS000G021082P05LogH5_exact hBridge32
theorem q11EdgeS000G021082P05LogH3_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 3 3 = q11EdgeS000G021082P05LogH3 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH3 = N3.frac (359711048003205552414636019686746323031688268261735) (2505661461329143502375218218626774482725931347317597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH4 = N3.frac (63072035074042898950641332) (564743223831385775374375419) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564743223831385775374375419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357951637332734786053602602660967783246561621045371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (63072035074042898950641332 : Int) * (357951637332734786053602602660967783246561621045371 : Int) = (251344381495823765861916717968362826446663888052 : Int) * 5704477008397836114892681 * 564743223831385775374375419 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH4) = N3.frac (251344381495823765861916717968362826446663888052) (357951637332734786053602602660967783246561621045371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357951637332734786053602602660967783246561621045371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2505661461329143502375218218626774482725931347317597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357951637332734786053602602660967783246561621045371 + (251344381495823765861916717968362826446663888052 : Int) * 7) * (2505661461329143502375218218626774482725931347317597 : Int) = (359711048003205552414636019686746323031688268261735 : Int) * 7 * 357951637332734786053602602660967783246561621045371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH4)) = N3.frac (359711048003205552414636019686746323031688268261735) (2505661461329143502375218218626774482725931347317597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2505661461329143502375218218626774482725931347317597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2505661461329143502375218218626774482725931347317597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359711048003205552414636019686746323031688268261735 : Int) * 2505661461329143502375218218626774482725931347317597 = (359711048003205552414636019686746323031688268261735 : Int) * 2505661461329143502375218218626774482725931347317597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH4)) = q11EdgeS000G021082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 3 2 q11EdgeS000G021082P05LogH4 q11EdgeS000G021082P05LogH3 q11EdgeS000G021082P05LogH4_exact hBridge32
theorem q11EdgeS000G021082P05LogH2_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 2 4 = q11EdgeS000G021082P05LogH2 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH2 = N3.frac (14357993976518494386345807265503199416685488143792870389321793419720490337632) (71467440984903114253217649110166100533777295436718534432858301176764389037785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH3 = N3.frac (359711048003205552414636019686746323031688268261735) (2505661461329143502375218218626774482725931347317597) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2505661461329143502375218218626774482725931347317597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14293488196980622850643529822033220106755459087343706886571660235352877807557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (359711048003205552414636019686746323031688268261735 : Int) * (14293488196980622850643529822033220106755459087343706886571660235352877807557 : Int) = (12901155907574307140455488693995861986005811289832700550026636873522506015 : Int) * 5704477008397836114892681 * 2505661461329143502375218218626774482725931347317597 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH3) = N3.frac (12901155907574307140455488693995861986005811289832700550026636873522506015) (14293488196980622850643529822033220106755459087343706886571660235352877807557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14293488196980622850643529822033220106755459087343706886571660235352877807557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71467440984903114253217649110166100533777295436718534432858301176764389037785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14293488196980622850643529822033220106755459087343706886571660235352877807557 + (12901155907574307140455488693995861986005811289832700550026636873522506015 : Int) * 5) * (71467440984903114253217649110166100533777295436718534432858301176764389037785 : Int) = (14357993976518494386345807265503199416685488143792870389321793419720490337632 : Int) * 5 * 14293488196980622850643529822033220106755459087343706886571660235352877807557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH3)) = N3.frac (14357993976518494386345807265503199416685488143792870389321793419720490337632) (71467440984903114253217649110166100533777295436718534432858301176764389037785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71467440984903114253217649110166100533777295436718534432858301176764389037785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71467440984903114253217649110166100533777295436718534432858301176764389037785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14357993976518494386345807265503199416685488143792870389321793419720490337632 : Int) * 71467440984903114253217649110166100533777295436718534432858301176764389037785 = (14357993976518494386345807265503199416685488143792870389321793419720490337632 : Int) * 71467440984903114253217649110166100533777295436718534432858301176764389037785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH3)) = q11EdgeS000G021082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 2 3 q11EdgeS000G021082P05LogH3 q11EdgeS000G021082P05LogH2 q11EdgeS000G021082P05LogH3_exact hBridge32
theorem q11EdgeS000G021082P05LogH1_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 1 5 = q11EdgeS000G021082P05LogH1 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH1 = N3.frac (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089) (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH2 = N3.frac (14357993976518494386345807265503199416685488143792870389321793419720490337632) (71467440984903114253217649110166100533777295436718534432858301176764389037785) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71467440984903114253217649110166100533777295436718534432858301176764389037785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (14357993976518494386345807265503199416685488143792870389321793419720490337632 : Int) * (407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585 : Int) = (514954210718118335072345537806792190740349300924576078241311226908206124835134464854941238569091168 : Int) * 5704477008397836114892681 * 71467440984903114253217649110166100533777295436718534432858301176764389037785 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH2) = N3.frac (514954210718118335072345537806792190740349300924576078241311226908206124835134464854941238569091168) (407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585 + (514954210718118335072345537806792190740349300924576078241311226908206124835134464854941238569091168 : Int) * 3) * (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 : Int) = (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089 : Int) * 3 * 407684373947409019427832983695596598008829732767387668388263383303080679588075728528431795138128951585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH2)) = N3.frac (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089) (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089 : Int) * 1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 = (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089 : Int) * 1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH2)) = q11EdgeS000G021082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 1 4 q11EdgeS000G021082P05LogH2 q11EdgeS000G021082P05LogH1 q11EdgeS000G021082P05LogH2_exact hBridge32
theorem q11EdgeS000G021082P05LogH0_exact : hsum (q11EdgeS000G021082P05LogY ^ 2) 0 6 = q11EdgeS000G021082P05LogH0 := by
  have hBridge1 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt2 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge6 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge8 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P05LogH0 = N3.frac (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972) (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P05LogH1 = N3.frac (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089) (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755) := rfl
  have hInt19 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35865331296300187424649 : Int) * (409229236579563374433050020309016974581050780670161396622987316983805297962581131922996618853836225089 : Int) * (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) = (4892380715352682585896310208359454488501252668429027507079720810933925362155441612844128204347119896445159939969163596939587 : Int) * 5704477008397836114892681 * 1223053121842227058283498951086789794026489198302163005164790149909242038764227185585295385414386854755 := rfl
  have hBridge23 : ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH1) = N3.frac (4892380715352682585896310208359454488501252668429027507079720810933925362155441612844128204347119896445159939969163596939587) (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 + (4892380715352682585896310208359454488501252668429027507079720810933925362155441612844128204347119896445159939969163596939587 : Int) * 1) * (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) = (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972 : Int) * 1 * 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH1)) = N3.frac (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972) (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972 : Int) * 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 = (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972 : Int) * 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P05LogY ^ 2) * q11EdgeS000G021082P05LogH1)) = q11EdgeS000G021082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 0 5 q11EdgeS000G021082P05LogH1 q11EdgeS000G021082P05LogH0 q11EdgeS000G021082P05LogH1_exact hBridge32
theorem q11EdgeS000G021082P05LogP0_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P05LogP0 := by
  have hBridge1 : q11EdgeS000G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P05LogP1_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P05LogP1 := by
  have hBridge1 : q11EdgeS000G021082P05LogP1 = N3.frac (35865331296300187424649) (5704477008397836114892681) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35865331296300187424649 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 1 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP0 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35865331296300187424649 : Int) * 5704477008397836114892681 = (35865331296300187424649 : Int) * 5704477008397836114892681 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP0 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 0 q11EdgeS000G021082P05LogP0 q11EdgeS000G021082P05LogP1 q11EdgeS000G021082P05LogP0_exact hBridge19
theorem q11EdgeS000G021082P05LogP2_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P05LogP2 := by
  have hBridge1 : q11EdgeS000G021082P05LogP2 = N3.frac (1286321988993369682487948955520125399052773201) (32541057939339526004872963878269798476960147367761) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP1 = N3.frac (35865331296300187424649) (5704477008397836114892681) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32541057939339526004872963878269798476960147367761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35865331296300187424649 : Int) * (35865331296300187424649 : Int) * (32541057939339526004872963878269798476960147367761 : Int) = (1286321988993369682487948955520125399052773201 : Int) * 5704477008397836114892681 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP1 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (1286321988993369682487948955520125399052773201) (32541057939339526004872963878269798476960147367761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32541057939339526004872963878269798476960147367761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32541057939339526004872963878269798476960147367761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1286321988993369682487948955520125399052773201 : Int) * 32541057939339526004872963878269798476960147367761 = (1286321988993369682487948955520125399052773201 : Int) * 32541057939339526004872963878269798476960147367761 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP1 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 1 q11EdgeS000G021082P05LogP1 q11EdgeS000G021082P05LogP2 q11EdgeS000G021082P05LogP1_exact hBridge19
theorem q11EdgeS000G021082P05LogP3_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P05LogP3 := by
  have hBridge1 : q11EdgeS000G021082P05LogP3 = N3.frac (46134364288963006894977917786188917664427671337246583907249674031449) (185629716843904192865500387299132728659161806329139050474956626433154257241) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP2 = N3.frac (1286321988993369682487948955520125399052773201) (32541057939339526004872963878269798476960147367761) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (32541057939339526004872963878269798476960147367761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185629716843904192865500387299132728659161806329139050474956626433154257241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1286321988993369682487948955520125399052773201 : Int) * (35865331296300187424649 : Int) * (185629716843904192865500387299132728659161806329139050474956626433154257241 : Int) = (46134364288963006894977917786188917664427671337246583907249674031449 : Int) * 32541057939339526004872963878269798476960147367761 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP2 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (46134364288963006894977917786188917664427671337246583907249674031449) (185629716843904192865500387299132728659161806329139050474956626433154257241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185629716843904192865500387299132728659161806329139050474956626433154257241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185629716843904192865500387299132728659161806329139050474956626433154257241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46134364288963006894977917786188917664427671337246583907249674031449 : Int) * 185629716843904192865500387299132728659161806329139050474956626433154257241 = (46134364288963006894977917786188917664427671337246583907249674031449 : Int) * 185629716843904192865500387299132728659161806329139050474956626433154257241 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP2 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 2 q11EdgeS000G021082P05LogP2 q11EdgeS000G021082P05LogP3 q11EdgeS000G021082P05LogP2_exact hBridge19
theorem q11EdgeS000G021082P05LogP4_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P05LogP4 := by
  have hBridge1 : q11EdgeS000G021082P05LogP4 = N3.frac (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401) (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP3 = N3.frac (46134364288963006894977917786188917664427671337246583907249674031449) (185629716843904192865500387299132728659161806329139050474956626433154257241) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (185629716843904192865500387299132728659161806329139050474956626433154257241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46134364288963006894977917786188917664427671337246583907249674031449 : Int) * (35865331296300187424649 : Int) * (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 : Int) = (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401 : Int) * 185629716843904192865500387299132728659161806329139050474956626433154257241 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP3 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401) (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401 : Int) * 1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 = (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401 : Int) * 1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP3 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 3 q11EdgeS000G021082P05LogP3 q11EdgeS000G021082P05LogP4 q11EdgeS000G021082P05LogP3_exact hBridge19
theorem q11EdgeS000G021082P05LogP5_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P05LogP5 := by
  have hBridge1 : q11EdgeS000G021082P05LogP5 = N3.frac (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249) (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP4 = N3.frac (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401) (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1654624259367858674580437899100551076430325489354421322935031941299716475456049408743786401 : Int) * (35865331296300187424649 : Int) * (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 : Int) = (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249 : Int) * 1058920451811451998513851905702848306516440864330877060748736060527482284644352541632290376982153121 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP4 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249) (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249 : Int) * 6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 = (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249 : Int) * 6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP4 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 4 q11EdgeS000G021082P05LogP4 q11EdgeS000G021082P05LogP5 q11EdgeS000G021082P05LogP4_exact hBridge19
theorem q11EdgeS000G021082P05LogP6_exact : (q11EdgeS000G021082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P05LogP6 := by
  have hBridge1 : q11EdgeS000G021082P05LogP6 = N3.frac (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601) (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081) := rfl
  have hBridge2 : q11EdgeS000G021082P05LogP5 = N3.frac (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249) (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401) := rfl
  have hBridge3 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hInt4 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge8 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge10 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge9.trans hBridge8
  have hInt11 : (6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59343647233123580293116255560243580985868711277939946082165648061589915019501981562541845143123002077997138398249 : Int) * (35865331296300187424649 : Int) * (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 : Int) = (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601 : Int) * 6040587371080676675146988857228665643456432926597841537201384409611289795079185328362247746421963796794971419026417224207401 * 5704477008397836114892681 := rfl
  have hBridge15 : (q11EdgeS000G021082P05LogP5 * (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601) (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601 : Int) * 34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 = (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601 : Int) * 34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 := rfl
  have hBridge19 : (q11EdgeS000G021082P05LogP5 * (q11EdgeS000G021082P05LogY ^ 2)) = q11EdgeS000G021082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05LogY ^ 2) 5 q11EdgeS000G021082P05LogP5 q11EdgeS000G021082P05LogP6 q11EdgeS000G021082P05LogP5_exact hBridge19
def q11EdgeS000G021082P05LogPositive : QI := ⟨((936855199345 : Rat) / 1099511627776), ((468427599673 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082P05LogPositive_exact : logPos q11EdgeS000G021082P05LogArgument q11EdgeS000G021082P05LogK = q11EdgeS000G021082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P05LogArgument q11EdgeS000G021082P05LogK q11EdgeS000G021082P05LogDown q11EdgeS000G021082P05LogUp q11EdgeS000G021082P05LogY q11EdgeS000G021082P05LogH0 q11EdgeS000G021082P05LogP6 q11EdgeS000G021082P05LogPositive
    q11EdgeS000G021082P05LogDown_exact q11EdgeS000G021082P05LogUp_exact q11EdgeS000G021082P05LogY_exact q11EdgeS000G021082P05LogH0_exact q11EdgeS000G021082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05LogDown = N3.frac (1288893071683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082P05LogUp = N3.frac (322223267921) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G021082P05LogY = N3.frac (189381443907) (2388404699459) := rfl
  have hBridge7 : q11EdgeS000G021082P05LogH0 = N3.frac (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972) (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385) := rfl
  have hBridge8 : q11EdgeS000G021082P05LogP6 = N3.frac (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601) (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288893071683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288893071682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388404699459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388404699458 rfl
  have hInt15 : (0 : Int) * 2388404699459 ≤ (189381443907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189381443907 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G021082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189381443907 : Int) * (2330518518581413202517487020241395727219227929408598019329612718511280496467641793032309510576803181662509156265139794916788972 : Int) * (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) = (441356962100950641625354699310446458513757687205142161481182352794777847888529815867717227015963474963397608782100469690547354433374193604 : Int) * 2388404699459 * 2325626137866060519931590710033036272730726676740168991822532997700346571105486351419465382372456061766063996325170631319849385 := rfl
  have hBridge21 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0) = N3.frac (441356962100950641625354699310446458513757687205142161481182352794777847888529815867717227015963474963397608782100469690547354433374193604) (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (441356962100950641625354699310446458513757687205142161481182352794777847888529815867717227015963474963397608782100469690547354433374193604 : Int) * (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) = (882713924201901283250709398620892917027515374410284322962364705589555695777059631735434454031926949926795217564200939381094708866748387208 : Int) * 1 * 5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) = N3.frac (882713924201901283250709398620892917027515374410284322962364705589555695777059631735434454031926949926795217564200939381094708866748387208) (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82300584852518313011059455282039676967704874053922630240764668827430429082337042016067464778168289494800942797170796730101211269652303526673516648247342276444179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189381443907 : Int) * (2128379568346745168754461416007283055814975271591169095529801538939949737907149645195102084377046723025274463599990607704465996241039601 : Int) * (82300584852518313011059455282039676967704874053922630240764668827430429082337042016067464778168289494800942797170796730101211269652303526673516648247342276444179 : Int) = (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 2388404699459 * 34458391775548048017838412920427705722424789588529297990478338549693529843464653063771747763546439610874809711542632948279567401065468298002400932081 := rfl
  have hBridge31 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) = N3.frac (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107) (82300584852518313011059455282039676967704874053922630240764668827430429082337042016067464778168289494800942797170796730101211269652303526673516648247342276444179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388404699459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189381443907 : Int) * (189381443907 : Int) * (5704477008397836114892681 : Int) = (35865331296300187424649 : Int) * 2388404699459 * 2388404699459 := rfl
  have hBridge36 : (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) = N3.frac (35865331296300187424649) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G021082P05LogY ^ 2) = (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogY) := pow_two q11EdgeS000G021082P05LogY
  have hBridge38 : (q11EdgeS000G021082P05LogY ^ 2) = N3.frac (35865331296300187424649) (5704477008397836114892681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5704477008397836114892681 - (35865331296300187424649 : Int) * 1) * (5704477008397836114892681 : Int) = (5668611677101535927468032 : Int) * 1 * 5704477008397836114892681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2)) = N3.frac (5668611677101535927468032) (5704477008397836114892681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82300584852518313011059455282039676967704874053922630240764668827430429082337042016067464778168289494800942797170796730101211269652303526673516648247342276444179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5704477008397836114892681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81783142545840691468142908474503721157110747845532770929985426569582241858466545977793992370465706842197770386375652711593962163320822422247635096869584280485888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5668611677101535927468032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 5704477008397836114892681 * (81783142545840691468142908474503721157110747845532770929985426569582241858466545977793992370465706842197770386375652711593962163320822422247635096869584280485888 : Int) = (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 82300584852518313011059455282039676967704874053922630240764668827430429082337042016067464778168289494800942797170796730101211269652303526673516648247342276444179 * (5668611677101535927468032 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))) = N3.frac (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107) (81783142545840691468142908474503721157110747845532770929985426569582241858466545977793992370465706842197770386375652711593962163320822422247635096869584280485888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81783142545840691468142908474503721157110747845532770929985426569582241858466545977793992370465706842197770386375652711593962163320822422247635096869584280485888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * (40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 : Int) = (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 1 * 81783142545840691468142908474503721157110747845532770929985426569582241858466545977793992370465706842197770386375652711593962163320822422247635096869584280485888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2)))) = N3.frac (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107) (40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G021082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G021082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G021082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G021082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((322223267921 : Int) * 1099511627776 - (1288893071683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288893071683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288893071683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288893071683 : Int) = (1 : Int) * 1099511627776 * (1288893071683 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) / q11EdgeS000G021082P05LogDown) = N3.frac (1) (1288893071683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((882713924201901283250709398620892917027515374410284322962364705589555695777059631735434454031926949926795217564200939381094708866748387208 : Int) * 40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 - (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715) * (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) = (357411604162193380615017749972208641220663483639307773317946803529073400764707274529510673095617437496974867833456715390230441193763820679855126418244580690263019 : Int) * 5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 * 40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) = N3.frac (357411604162193380615017749972208641220663483639307773317946803529073400764707274529510673095617437496974867833456715390230441193763820679855126418244580690263019) (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G021082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((357411604162193380615017749972208641220663483639307773317946803529073400764707274529510673095617437496974867833456715390230441193763820679855126418244580690263019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920) * (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Int) = (182754979864996615912321281264231447369774064309111909738796259139324953559102412282390206644903480383284727274557807701867329103479459051305603499677610686743779751137582918139 : Int) * 2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogK : Rat) * L2.lo)) = N3.frac (182754979864996615912321281264231447369774064309111909738796259139324953559102412282390206644903480383284727274557807701867329103479459051305603499677610686743779751137582918139) (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((882713924201901283250709398620892917027515374410284322962364705589555695777059631735434454031926949926795217564200939381094708866748387208 : Int) * 40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 + (403075595835663992902496283711579067938295289567435080701629034593598367530862212105771177463590455014929181171541134558710169100511314048147161107 : Int) * 5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715) * (321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560 : Int) = (51058800594605388418651381858775416544553108190968712257114174483992939994073224335705581134135581760927980397644051085737044388366468399779454666112839553997827 : Int) * 5554536396863983175703516189036250414932676805594277166746767953036606590301340302548034674627740436602058819908379642134378162882070982715 * 40891571272920345734071454237251860578555373922766385464992713284791120929233272988896996185232853421098885193187826355796981081660411211123817548434792140242944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) = N3.frac (51058800594605388418651381858775416544553108190968712257114174483992939994073224335705581134135581760927980397644051085737044388366468399779454666112839553997827) (321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288893071683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((51058800594605388418651381858775416544553108190968712257114174483992939994073224335705581134135581760927980397644051085737044388366468399779454666112839553997827 : Int) * 1288893071683 + (1 : Int) * 321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560) * (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) = (357411604163982655317775946178052158925864333284893609483219759556704822304349779159715512456208815733790044901877828063996556471566921795256186756998718480811029 : Int) * 321290917144374145053418569006978904545792223678878742939228461523358807301118573484190684312543848308634097946475778509833422784474659515972852166273366816194560 * 1288893071683 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) / q11EdgeS000G021082P05LogDown)) = N3.frac (357411604163982655317775946178052158925864333284893609483219759556704822304349779159715512456208815733790044901877828063996556471566921795256186756998718480811029) (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G021082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((357411604163982655317775946178052158925864333284893609483219759556704822304349779159715512456208815733790044901877828063996556471566921795256186756998718480811029 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920) * (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Int) = (182754979865167254445437357984073798970475852222304152217843414671530875947199899146562984870964272185805909512050266008363620642044945154837430882551666588000323860974534514181 : Int) * 2249036420010619015373929983048852331820545565752151200574599230663511651107830014389334790187806938160438685625330449568833959491322616611809965163913567713361920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) / q11EdgeS000G021082P05LogDown)) + ((q11EdgeS000G021082P05LogK : Rat) * L2.hi)) = N3.frac (182754979865167254445437357984073798970475852222304152217843414671530875947199899146562984870964272185805909512050266008363620642044945154837430882551666588000323860974534514181) (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936855199345 : Int) * 214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 ≤ (182754979864996615912321281264231447369774064309111909738796259139324953559102412282390206644903480383284727274557807701867329103479459051305603499677610686743779751137582918139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23422037180699295482530747585810553518130132569883182890840806261633858884505841686732853831024046581069806002570321721398643326327337634118705440809912976111982053184046628864 rfl
  have hInt114 : (182754979864996615912321281264231447369774064309111909738796259139324953559102412282390206644903480383284727274557807701867329103479459051305603499677610686743779751137582918139 : Int) * 1099511627776 < ((936855199345 : Int)+1) * 214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191062789861939389302733265995355936256625876126878062891496309089424304864028362261224641876278708599330917037565104758783428310952422403476086464012776815888017946815953371135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogK : Rat) * L2.lo))) = N3.frac (936855199345) 1099511627776 := root129_rdn_cert (936855199345 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936855199346 : Int)-1) * 214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 < (182754979865167254445437357984073798970475852222304152217843414671530875947199899146562984870964272185805909512050266008363620642044945154837430882551666588000323860974534514181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211041088488465691271293474177152565905654845122714735569218123226222848685895044731083752952526269246340455102120146596991748993314526001821894630611450955283565371044665491455 rfl
  have hInt118 : (182754979865167254445437357984073798970475852222304152217843414671530875947199899146562984870964272185805909512050266008363620642044945154837430882551666588000323860974534514181 : Int) * 1099511627776 ≤ (936855199346 : Int) * 214484827042638684785264013581166489774756008696761245782337115351058163748534203947957495707302755180400723040135426480182071637279760037594791904822689792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3443738554172993513970539404013923869101163574046510213118992124835315062639159216873742754776485934060267938015279883190322643965234035772897274211238836716434628955334508544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) / q11EdgeS000G021082P05LogDown)) + ((q11EdgeS000G021082P05LogK : Rat) * L2.hi))) = N3.frac (936855199346) 1099511627776 := root129_rup_cert (936855199346 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G021082P05LogPositive.lo = N3.frac (936855199345) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G021082P05LogPositive.hi = N3.frac (468427599673) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936855199345 : Int) * 1099511627776 = (936855199345 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogK : Rat) * L2.lo))) = q11EdgeS000G021082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936855199346 : Int) * 549755813888 = (468427599673 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G021082P05LogY * q11EdgeS000G021082P05LogP6) / ((1 : Rat) - (q11EdgeS000G021082P05LogY ^ 2))))) + ((q11EdgeS000G021082P05LogUp - q11EdgeS000G021082P05LogDown) / q11EdgeS000G021082P05LogDown)) + ((q11EdgeS000G021082P05LogK : Rat) * L2.hi))) = q11EdgeS000G021082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G021082P05LogValue : QI := ⟨((936855199345 : Rat) / 1099511627776), ((468427599673 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082P05LogValue_exact : logI q11EdgeS000G021082P05LogArgument = q11EdgeS000G021082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P05LogArgument q11EdgeS000G021082P05LogK q11EdgeS000G021082P05LogPositive q11EdgeS000G021082P05LogValue q11EdgeS000G021082P05LogK_exact q11EdgeS000G021082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05LogArgument = N3.frac (57269490079475980472605204691468447088089) (24427344534069560246637880590040506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24427344534069560246637880590040506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24427344534069560246637880590040506249999 rfl
  have hInt7 : (0 : Int) * 24427344534069560246637880590040506250000 < (57269490079475980472605204691468447088089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57269490079475980472605204691468447088088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P05LogPositive.lo = N3.frac (936855199345) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P05LogPositive.hi = N3.frac (468427599673) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G021082P05LogValue.lo = N3.frac (936855199345) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P05LogValue.hi = N3.frac (468427599673) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936855199345 : Int) * 1099511627776 = (936855199345 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P05LogPositive.lo = q11EdgeS000G021082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468427599673 : Int) * 549755813888 = (468427599673 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G021082P05LogPositive.hi = q11EdgeS000G021082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P05AtanMagnitude : Rat := ((239237682352494194533 : Rat) / 5900967893750000000)
def q11EdgeS000G021082P05AtanReduced : Rat := ((5900967893750000000 : Rat) / 239237682352494194533)
def q11EdgeS000G021082P05AtanRatio : Rat := ((5900967893750000000 : Rat) / 239237682352494194533)
def q11EdgeS000G021082P05AtanDown : Rat := ((6780059427 : Rat) / 274877906944)
def q11EdgeS000G021082P05AtanUp : Rat := ((27120237709 : Rat) / 1099511627776)
def q11EdgeS000G021082P05AtanIndex : Nat := 0
theorem q11EdgeS000G021082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P05AtanArgument = q11EdgeS000G021082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P05AtanArgument = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt5 : (0 : Int) * 5900967893750000000 ≤ (239237682352494194533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239237682352494194533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P05AtanMagnitude = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hInt8 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239237682352494194533 : Int) * 5900967893750000000 = (239237682352494194533 : Int) * 5900967893750000000 := rfl
  have hBridge11 : q11EdgeS000G021082P05AtanArgument = q11EdgeS000G021082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P05AtanMagnitude = q11EdgeS000G021082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P05AtanMagnitude = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt5 : (1 : Int) * 5900967893750000000 < (239237682352494194533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233336714458744194532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5900967893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5900967893750000000 * (239237682352494194533 : Int) = (5900967893750000000 : Int) * 1 * (239237682352494194533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P05AtanMagnitude) = N3.frac (5900967893750000000) (239237682352494194533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P05AtanReduced = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hInt14 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5900967893750000000 : Int) * 239237682352494194533 = (5900967893750000000 : Int) * 239237682352494194533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P05AtanMagnitude) = q11EdgeS000G021082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P05AtanIndex_exact : atIdx q11EdgeS000G021082P05AtanReduced = q11EdgeS000G021082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P05AtanReduced = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239237682352494194533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239237682352494194532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5900967893750000000 : Int) * 8 < (1 : Int) * 239237682352494194533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192029939202494194532 rfl
  have hBridge13 : q11EdgeS000G021082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P05AtanIndex]
theorem q11EdgeS000G021082P05AtanRatio_exact : (q11EdgeS000G021082P05AtanReduced - (q11EdgeS000G021082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P05AtanReduced * ((q11EdgeS000G021082P05AtanIndex : Rat) / 4)) = q11EdgeS000G021082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P05AtanReduced = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5900967893750000000 : Int) * 1 - (0 : Int) * 239237682352494194533) * (239237682352494194533 : Int) = (5900967893750000000 : Int) * 239237682352494194533 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P05AtanReduced - ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5900967893750000000) (239237682352494194533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5900967893750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239237682352494194533 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P05AtanReduced * ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P05AtanReduced * ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5900967893750000000 : Int) * 1 * (239237682352494194533 : Int) = (5900967893750000000 : Int) * 239237682352494194533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P05AtanReduced - ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P05AtanReduced * ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5900967893750000000) (239237682352494194533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P05AtanRatio = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hInt35 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239237682352494194533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5900967893750000000 : Int) * 239237682352494194533 = (5900967893750000000 : Int) * 239237682352494194533 := rfl
  have hBridge38 : ((q11EdgeS000G021082P05AtanReduced - ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P05AtanReduced * ((q11EdgeS000G021082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P05AtanDown_exact : rdn q11EdgeS000G021082P05AtanRatio = q11EdgeS000G021082P05AtanDown := by
  have hBridge1 : q11EdgeS000G021082P05AtanRatio = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hInt2 : 0 < (239237682352494194533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27120237708 : Int) * 239237682352494194533 ≤ (5900967893750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200337514375045949636 rfl
  have hInt4 : (5900967893750000000 : Int) * 1099511627776 < ((27120237708 : Int)+1) * 239237682352494194533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38900167977448244896 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P05AtanRatio) = N3.frac (27120237708) 1099511627776 := root129_rdn_cert (27120237708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27120237708 : Int) * 274877906944 = (6780059427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P05AtanRatio) = q11EdgeS000G021082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P05AtanUp_exact : rup q11EdgeS000G021082P05AtanRatio = q11EdgeS000G021082P05AtanUp := by
  have hBridge1 : q11EdgeS000G021082P05AtanRatio = N3.frac (5900967893750000000) (239237682352494194533) := rfl
  have hInt2 : 0 < (239237682352494194533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27120237709 : Int)-1) * 239237682352494194533 < (5900967893750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200337514375045949635 rfl
  have hInt4 : (5900967893750000000 : Int) * 1099511627776 ≤ (27120237709 : Int) * 239237682352494194533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38900167977448244897 rfl
  have hBridge5 : (rup q11EdgeS000G021082P05AtanRatio) = N3.frac (27120237709) 1099511627776 := root129_rup_cert (27120237709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P05AtanUp = N3.frac (27120237709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27120237709 : Int) * 1099511627776 = (27120237709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P05AtanRatio) = q11EdgeS000G021082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P05AtanH0 : Rat := ((947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G021082P05AtanH1 : Rat := ((12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G021082P05AtanH2 : Rat := ((33200227043254075491130787569321506163212373569609698431802253196186517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G021082P05AtanH3 : Rat := ((62769196960767707222674487568268321163578365111 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G021082P05AtanH4 : Rat := ((830722778132554693495535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G021082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P05AtanP1 : Rat := ((45969205833651568329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G021082P05AtanP2 : Rat := ((2113167884976625381149554267401355852241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G021082P05AtanP3 : Rat := ((97140649465552633807506622278031052368051183926732039275289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G021082P05AtanP4 : Rat := ((4465478510096584237242791292680898797806677813208848907379212644822099424722081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G021082P05AtanP5 : Rat := ((205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G021082P05AtanP6 : Rat := ((9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G021082P05AtanH6_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 6 0 = q11EdgeS000G021082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P05AtanH5_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 5 1 = q11EdgeS000G021082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45969205833651568329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH6)) = q11EdgeS000G021082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 5 0 q11EdgeS000G021082P05AtanH6 q11EdgeS000G021082P05AtanH5 q11EdgeS000G021082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e84317d576f6e32e : q11EdgeS000G021082P05AtanH4 = N3.frac (830722778132554693495535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanH4_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 4 2 = q11EdgeS000G021082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH4 = N3.frac (830722778132554693495535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e84317d576f6e32e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45969205833651568329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-45969205833651568329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH5) = N3.frac (-45969205833651568329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-45969205833651568329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830722778132554693495535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH5)) = N3.frac (830722778132554693495535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830722778132554693495535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830722778132554693495535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH5)) = q11EdgeS000G021082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 4 1 q11EdgeS000G021082P05AtanH5 q11EdgeS000G021082P05AtanH4 q11EdgeS000G021082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_233991b0af887f64 : q11EdgeS000G021082P05AtanH3 = N3.frac (62769196960767707222674487568268321163578365111) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanH3_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 3 3 = q11EdgeS000G021082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH3 = N3.frac (62769196960767707222674487568268321163578365111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_233991b0af887f64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH4 = N3.frac (830722778132554693495535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e84317d576f6e32e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45969205833651568329 : Int) * (830722778132554693495535 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4243074042075363412870726787066405323212335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH4) = N3.frac (-4243074042075363412870726787066405323212335) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4243074042075363412870726787066405323212335 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62769196960767707222674487568268321163578365111 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH4)) = N3.frac (62769196960767707222674487568268321163578365111) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62769196960767707222674487568268321163578365111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62769196960767707222674487568268321163578365111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH4)) = q11EdgeS000G021082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 3 2 q11EdgeS000G021082P05AtanH4 q11EdgeS000G021082P05AtanH3 q11EdgeS000G021082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eaaedcaa5611d08e : q11EdgeS000G021082P05AtanH2 = N3.frac (33200227043254075491130787569321506163212373569609698431802253196186517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanH2_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 2 4 = q11EdgeS000G021082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH2 = N3.frac (33200227043254075491130787569321506163212373569609698431802253196186517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eaaedcaa5611d08e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH3 = N3.frac (62769196960767707222674487568268321163578365111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_233991b0af887f64
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-45969205833651568329 : Int) * (62769196960767707222674487568268321163578365111 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-2885450135102547179795003577335765341717671792057372983478926169519 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH3) = N3.frac (-2885450135102547179795003577335765341717671792057372983478926169519) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-2885450135102547179795003577335765341717671792057372983478926169519 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33200227043254075491130787569321506163212373569609698431802253196186517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH3)) = N3.frac (33200227043254075491130787569321506163212373569609698431802253196186517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33200227043254075491130787569321506163212373569609698431802253196186517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33200227043254075491130787569321506163212373569609698431802253196186517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH3)) = q11EdgeS000G021082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 2 3 q11EdgeS000G021082P05AtanH3 q11EdgeS000G021082P05AtanH2 q11EdgeS000G021082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a918cd0ed0342e6b : q11EdgeS000G021082P05AtanH1 = N3.frac (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanH1_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 1 5 = q11EdgeS000G021082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH1 = N3.frac (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a918cd0ed0342e6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH2 = N3.frac (33200227043254075491130787569321506163212373569609698431802253196186517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eaaedcaa5611d08e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-45969205833651568329 : Int) * (33200227043254075491130787569321506163212373569609698431802253196186517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1526188070675311806824905408387734014547284478548404668203449446718083445205827819054020093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH2) = N3.frac (-1526188070675311806824905408387734014547284478548404668203449446718083445205827819054020093) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1526188070675311806824905408387734014547284478548404668203449446718083445205827819054020093 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH2)) = N3.frac (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH2)) = q11EdgeS000G021082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 1 4 q11EdgeS000G021082P05AtanH2 q11EdgeS000G021082P05AtanH1 q11EdgeS000G021082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_97d744894f6aaee9 : q11EdgeS000G021082P05AtanH0 = N3.frac (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanH0_exact : hsum (-q11EdgeS000G021082P05AtanDown ^ 2) 0 6 = q11EdgeS000G021082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge8 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (-45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P05AtanH0 = N3.frac (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_97d744894f6aaee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P05AtanH1 = N3.frac (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a918cd0ed0342e6b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-45969205833651568329 : Int) * (12543563050008408355993150724376606270033403451546522089914014819682834556206536626632565775881 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-192205877244407594837855468951841786196697035987910434529215226793766487960295156890498945153692437897815457224283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH1) = N3.frac (-192205877244407594837855468951841786196697035987910434529215226793766487960295156890498945153692437897815457224283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-192205877244407594837855468951841786196697035987910434529215226793766487960295156890498945153692437897815457224283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH1)) = N3.frac (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P05AtanDown ^ 2)) * q11EdgeS000G021082P05AtanH1)) = q11EdgeS000G021082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P05AtanDown ^ 2) 0 5 q11EdgeS000G021082P05AtanH1 q11EdgeS000G021082P05AtanH0 q11EdgeS000G021082P05AtanH1_exact hBridge33
theorem q11EdgeS000G021082P05AtanP0_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d09daed0f5fa0ab6 : q11EdgeS000G021082P05AtanP1 = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP1_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP1 = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d09daed0f5fa0ab6
  have hBridge2 : q11EdgeS000G021082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP0 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45969205833651568329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (45969205833651568329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP0 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 0 q11EdgeS000G021082P05AtanP0 q11EdgeS000G021082P05AtanP1 q11EdgeS000G021082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6821fd33f3afb7b2 : q11EdgeS000G021082P05AtanP2 = N3.frac (2113167884976625381149554267401355852241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP2_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP2 = N3.frac (2113167884976625381149554267401355852241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6821fd33f3afb7b2
  have hBridge2 : q11EdgeS000G021082P05AtanP1 = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d09daed0f5fa0ab6
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45969205833651568329 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2113167884976625381149554267401355852241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP1 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (2113167884976625381149554267401355852241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2113167884976625381149554267401355852241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2113167884976625381149554267401355852241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP1 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 1 q11EdgeS000G021082P05AtanP1 q11EdgeS000G021082P05AtanP2 q11EdgeS000G021082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4835751f057ce14f : q11EdgeS000G021082P05AtanP3 = N3.frac (97140649465552633807506622278031052368051183926732039275289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP3_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP3 = N3.frac (97140649465552633807506622278031052368051183926732039275289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4835751f057ce14f
  have hBridge2 : q11EdgeS000G021082P05AtanP2 = N3.frac (2113167884976625381149554267401355852241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6821fd33f3afb7b2
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2113167884976625381149554267401355852241 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (97140649465552633807506622278031052368051183926732039275289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP2 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (97140649465552633807506622278031052368051183926732039275289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97140649465552633807506622278031052368051183926732039275289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (97140649465552633807506622278031052368051183926732039275289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP2 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 2 q11EdgeS000G021082P05AtanP2 q11EdgeS000G021082P05AtanP3 q11EdgeS000G021082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ec4438a4a945769 : q11EdgeS000G021082P05AtanP4 = N3.frac (4465478510096584237242791292680898797806677813208848907379212644822099424722081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP4_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP4 = N3.frac (4465478510096584237242791292680898797806677813208848907379212644822099424722081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9ec4438a4a945769
  have hBridge2 : q11EdgeS000G021082P05AtanP3 = N3.frac (97140649465552633807506622278031052368051183926732039275289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4835751f057ce14f
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97140649465552633807506622278031052368051183926732039275289 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4465478510096584237242791292680898797806677813208848907379212644822099424722081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP3 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (4465478510096584237242791292680898797806677813208848907379212644822099424722081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4465478510096584237242791292680898797806677813208848907379212644822099424722081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4465478510096584237242791292680898797806677813208848907379212644822099424722081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP3 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 3 q11EdgeS000G021082P05AtanP3 q11EdgeS000G021082P05AtanP4 q11EdgeS000G021082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e43fcbad25dd77b3 : q11EdgeS000G021082P05AtanP5 = N3.frac (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP5_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP5 = N3.frac (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e43fcbad25dd77b3
  have hBridge2 : q11EdgeS000G021082P05AtanP4 = N3.frac (4465478510096584237242791292680898797806677813208848907379212644822099424722081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9ec4438a4a945769
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4465478510096584237242791292680898797806677813208848907379212644822099424722081 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP4 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP4 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 4 q11EdgeS000G021082P05AtanP4 q11EdgeS000G021082P05AtanP5 q11EdgeS000G021082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ff525c2e26d5f83 : q11EdgeS000G021082P05AtanP6 = N3.frac (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanP6_exact : (q11EdgeS000G021082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P05AtanP6 = N3.frac (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8ff525c2e26d5f83
  have hBridge2 : q11EdgeS000G021082P05AtanP5 = N3.frac (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e43fcbad25dd77b3
  have hBridge3 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6780059427 : Int) * (6780059427 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (45969205833651568329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P05AtanDown ^ 2) = (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanDown) := pow_two q11EdgeS000G021082P05AtanDown
  have hBridge10 : (q11EdgeS000G021082P05AtanDown ^ 2) = N3.frac (45969205833651568329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205274500776377613883046218348776408313685264497216907568106042465897959474562636133536500606572649 : Int) * (45969205833651568329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P05AtanP5 * (q11EdgeS000G021082P05AtanDown ^ 2)) = N3.frac (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P05AtanP5 * (q11EdgeS000G021082P05AtanDown ^ 2)) = q11EdgeS000G021082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P05AtanDown ^ 2) 5 q11EdgeS000G021082P05AtanP5 q11EdgeS000G021082P05AtanP6 q11EdgeS000G021082P05AtanP5_exact hBridge19
def q11EdgeS000G021082P05AtanSeries : QI := ⟨((6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Rat) / (5005 * 2 ^ 494)), ((6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082P05AtanShifted : QI := ⟨((6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Rat) / (5005 * 2 ^ 494)), ((6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G021082P05AtanPositive : QI := ⟨((7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G021082P05AtanValue : QI := ⟨((1699994086423 : Rat) / 1099511627776), ((1699994086425 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7ec8ce509772c49 : q11EdgeS000G021082P05AtanSeries.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a256fd6cca0c89a8 : q11EdgeS000G021082P05AtanSeries.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanSeries_exact : atser q11EdgeS000G021082P05AtanRatio = q11EdgeS000G021082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P05AtanRatio q11EdgeS000G021082P05AtanDown q11EdgeS000G021082P05AtanUp q11EdgeS000G021082P05AtanH0 q11EdgeS000G021082P05AtanP6 q11EdgeS000G021082P05AtanSeries
    q11EdgeS000G021082P05AtanDown_exact q11EdgeS000G021082P05AtanUp_exact q11EdgeS000G021082P05AtanH0_exact q11EdgeS000G021082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05AtanDown = N3.frac (6780059427) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G021082P05AtanUp = N3.frac (27120237709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P05AtanH0 = N3.frac (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_97d744894f6aaee9
  have hBridge7 : q11EdgeS000G021082P05AtanP6 = N3.frac (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8ff525c2e26d5f83
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6780059427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6780059427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6780059427 : Int) * (947918568223497748450626546940753865398534529159586900012976594812868913638691335180265282813014590169011670559533477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6426944224512068552295945163642116255582023146413463548858688383991351178831258059032174375097200650363949100250183315455937679 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) = N3.frac (6426944224512068552295945163642116255582023146413463548858688383991351178831258059032174375097200650363949100250183315455937679) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6780059427 : Int) * (9436305778589371200180323564877947723385531738011180895266376777700600490045170521012973165433430853109793644326033521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) = N3.frac (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat)) = N3.frac (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6426944224512068552295945163642116255582023146413463548858688383991351178831258059032174375097200650363949100250183315455937679 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) - ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat))) = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6426944224512068552295945163642116255582023146413463548858688383991351178831258059032174375097200650363949100250183315455937679 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (63978713950179440967784906885960975566353262815710401260353097547782839736091578046816510299594963396579708664237408635574052467 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6312880286566554816857066744970295318665566566088558886518027196240190843017757261140749372698848906169101324192139462242751557677383622274106766529267 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) + ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat))) = N3.frac (6312880286566554816857066744970295318665566566088558886518027196240190843017757261140749372698848906169101324192139462242751557677383622274106766529267) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27120237709 : Int) * 274877906944 - (6780059427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G021082P05AtanUp - q11EdgeS000G021082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6312880286566554816857066744970295318665566566088558886518027196240190843017757261140749372698848906169101324192139462242751557677383622274106766529267 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) + ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P05AtanUp - q11EdgeS000G021082P05AtanDown)) = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P05AtanSeries.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7ec8ce509772c49
  have hBridge52 : q11EdgeS000G021082P05AtanSeries.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a256fd6cca0c89a8
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) - ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat))) = q11EdgeS000G021082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanH0) + ((q11EdgeS000G021082P05AtanDown * q11EdgeS000G021082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P05AtanUp - q11EdgeS000G021082P05AtanDown)) = q11EdgeS000G021082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3de022dfa0d0d360 : q11EdgeS000G021082P05AtanShifted.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4a2dc80b0f4b54c : q11EdgeS000G021082P05AtanShifted.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanShifted_exact : atanS q11EdgeS000G021082P05AtanReduced = q11EdgeS000G021082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P05AtanReduced q11EdgeS000G021082P05AtanRatio q11EdgeS000G021082P05AtanIndex q11EdgeS000G021082P05AtanSeries q11EdgeS000G021082P05AtanShifted
    q11EdgeS000G021082P05AtanIndex_exact q11EdgeS000G021082P05AtanRatio_exact q11EdgeS000G021082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05AtanSeries.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7ec8ce509772c49
  have hBridge5 : q11EdgeS000G021082P05AtanSeries.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a256fd6cca0c89a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P05AtanSeries.lo) = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P05AtanSeries.hi) = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P05AtanShifted.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3de022dfa0d0d360
  have hBridge17 : q11EdgeS000G021082P05AtanShifted.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4a2dc80b0f4b54c
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P05AtanSeries.lo) = q11EdgeS000G021082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P05AtanSeries.hi) = q11EdgeS000G021082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8cca42ed26dcdec0 : q11EdgeS000G021082P05AtanPositive.lo = N3.frac (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7029fcc78991252c : q11EdgeS000G021082P05AtanPositive.hi = N3.frac (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G021082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P05AtanPositive_exact : atanP q11EdgeS000G021082P05AtanMagnitude = q11EdgeS000G021082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P05AtanMagnitude q11EdgeS000G021082P05AtanReduced q11EdgeS000G021082P05AtanShifted q11EdgeS000G021082P05AtanPositive
    q11EdgeS000G021082P05AtanReduced_exact q11EdgeS000G021082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05AtanMagnitude = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt7 : (1 : Int) * 5900967893750000000 < (239237682352494194533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233336714458744194532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P05AtanShifted.lo = N3.frac (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3de022dfa0d0d360
  have hBridge24 : q11EdgeS000G021082P05AtanShifted.hi = N3.frac (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4a2dc80b0f4b54c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6312880286799375797023435544151054720808252178532717287173388917309557783619299637909232995498694423533734069512562913163670739793053425867784613139187 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P05AtanShifted.hi) = N3.frac (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (6312880286566554816807803135228657149120372187786368935331935183872093834047285376028956586102058391073052611261451340427385182005920817624714746129677 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P05AtanShifted.lo) = N3.frac (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P05AtanPositive.lo = N3.frac (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8cca42ed26dcdec0
  have hBridge46 : q11EdgeS000G021082P05AtanPositive.hi = N3.frac (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7029fcc78991252c
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P05AtanShifted.hi) = q11EdgeS000G021082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P05AtanShifted.lo) = q11EdgeS000G021082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P05AtanValue_exact : atanI q11EdgeS000G021082P05AtanArgument = q11EdgeS000G021082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P05AtanArgument q11EdgeS000G021082P05AtanMagnitude q11EdgeS000G021082P05AtanPositive q11EdgeS000G021082P05AtanValue
    q11EdgeS000G021082P05AtanMagnitude_exact q11EdgeS000G021082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05AtanArgument = N3.frac (239237682352494194533) (5900967893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5900967893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900967893749999999 rfl
  have hInt7 : (0 : Int) * 5900967893750000000 ≤ (239237682352494194533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239237682352494194533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P05AtanPositive.lo = N3.frac (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8cca42ed26dcdec0
  have hBridge10 : q11EdgeS000G021082P05AtanPositive.hi = N3.frac (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7029fcc78991252c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699994086423 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2228804961868481630030292324986018549743514549327962592684855771116912638171188544104937357851228507523444700203352735754464226224229082983795168045709442032894738432 rfl
  have hInt13 : (7549176969111248150158067127241789534691597848616852376906936408756702021045231154715032752076507459975326638617094844782353037214164011371506379134720488701755775257 : Int) * 1099511627776 < ((1699994086423 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2653804880110124969364987092237355625341402233183968847955794411047145347076601121114478906471514403618722109253722310367947373236657750753074310354290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P05AtanPositive.lo) = N3.frac (1699994086423) 1099511627776 := root129_rdn_cert (1699994086423 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699994086425 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2228804989744045882744331423713651404603561101639805324728621098883913196561824792282502628555668356653769922852188770565404936994262100023721877878469607343075098623 rfl
  have hInt17 : (7549176969115688857965523702317664577036258724286235474585977587621605885050268784094944007452969110946929271434281823893733380343998150034489001917209973834795591399 : Int) * 1099511627776 ≤ (1699994086425 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2653804852234560716650947993509722770481355680872126115912029083280144788685964872936913635767074554488396886604886275557006662466624733713147600521530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G021082P05AtanPositive.hi) = N3.frac (1699994086425) 1099511627776 := root129_rup_cert (1699994086425 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P05AtanValue.lo = N3.frac (1699994086423) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G021082P05AtanValue.hi = N3.frac (1699994086425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699994086423 : Int) * 1099511627776 = (1699994086423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P05AtanPositive.lo) = q11EdgeS000G021082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699994086425 : Int) * 1099511627776 = (1699994086425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P05AtanPositive.hi) = q11EdgeS000G021082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P05 : EV := ⟨⟨((-901818530503 : Rat) / 1099511627776), ((-450909265251 : Rat) / 549755813888)⟩, ⟨((936855199345 : Rat) / 2199023255552), ((468427599673 : Rat) / 1099511627776)⟩, ⟨((1699994086423 : Rat) / 1099511627776), ((1699994086425 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G021082P05AtU_exact : edge q11EdgeS000G021082P05U q11EdgeS000G021082Y = q11EdgeS000G021082P05 := by
  refine q11Edge082_exact q11EdgeS000G021082P05U q11EdgeS000G021082Y q11EdgeS000G021082P05LogArgument q11EdgeS000G021082P05AtanArgument q11EdgeS000G021082P05LogValue q11EdgeS000G021082P05AtanValue q11EdgeS000G021082P05
    q11EdgeS000G021082P05LogArgument_exact q11EdgeS000G021082P05AtanArgument_exact q11EdgeS000G021082P05LogValue_exact q11EdgeS000G021082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P05U = N3.frac (239237682352494194533) (156292496729912022500) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (156292496729912022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156292496729912022499 rfl
  have hInt18 : (0 : Int) * 156292496729912022500 ≤ (239237682352494194533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239237682352494194533 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P05LogValue.lo = N3.frac (936855199345) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P05LogValue.hi = N3.frac (468427599673) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936855199345 : Int) * (2199023255552 : Int) = (936855199345 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) = N3.frac (936855199345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (468427599673 : Int) * (1099511627776 : Int) = (468427599673 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) = N3.frac (468427599673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P05AtanValue.lo = N3.frac (1699994086423) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G021082P05AtanValue.hi = N3.frac (1699994086425) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936855199345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262168056207 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262168056207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239237682352494194533 : Int) * (-1262168056207 : Int) * (343690834977361449776494673920000 : Int) = (-301958160506315304511968736116331 : Int) * 156292496729912022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) - (1 : Rat))) = N3.frac (-301958160506315304511968736116331) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (1699994086423 : Int) * (2148067718608509061103091712 : Int) = (125395131544337322269453125 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.lo) = N3.frac (125395131544337322269453125) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343690834977361449776494673920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-301958160506315304511968736116331 : Int) * 2148067718608509061103091712 + (125395131544337322269453125 : Int) * 343690834977361449776494673920000) * (343690834977361449776494673920000 : Int) = (-281894939459221332948856236116331 : Int) * 343690834977361449776494673920000 * 2148067718608509061103091712 := rfl
  have hBridge57 : ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.lo)) = N3.frac (-281894939459221332948856236116331) (343690834977361449776494673920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((468427599673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631084028103 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631084028103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156292496729912022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239237682352494194533 : Int) * (-631084028103 : Int) * (171845417488680724888247336960000 : Int) = (-150979080253038033414808120960899 : Int) * 156292496729912022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) - (1 : Rat))) = N3.frac (-150979080253038033414808120960899) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (1699994086425 : Int) * (2148067718608509061103091712 : Int) = (125395131544484846466796875 : Int) * 62516998691964809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.hi) = N3.frac (125395131544484846466796875) (2148067718608509061103091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148067718608509061103091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150979080253038033414808120960899 : Int) * 2148067718608509061103091712 + (125395131544484846466796875 : Int) * 171845417488680724888247336960000) * (171845417488680724888247336960000 : Int) = (-140947469729479245697464370960899 : Int) * 171845417488680724888247336960000 * 2148067718608509061103091712 := rfl
  have hBridge77 : ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.hi)) = N3.frac (-140947469729479245697464370960899) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343690834977361449776494673920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-901818530503 : Int) * 343690834977361449776494673920000 ≤ (-281894939459221332948856236116331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7754945658682295264860274950144 rfl
  have hInt80 : (-281894939459221332948856236116331 : Int) * 1099511627776 < ((-901818530503 : Int)+1) * 343690834977361449776494673920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335935889318679154511634398969855 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.lo))) = N3.frac (-901818530503) 1099511627776 := root129_rdn_cert (-901818530503 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171845417488680724888247336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-901818530502 : Int)-1) * 171845417488680724888247336960000 < (-140947469729479245697464370960899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148376145232337361488314552549375 rfl
  have hInt84 : (-140947469729479245697464370960899 : Int) * 1099511627776 ≤ (-901818530502 : Int) * 171845417488680724888247336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23469272256343363399932784410624 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.hi))) = N3.frac (-901818530502) 1099511627776 := root129_rup_cert (-901818530502 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P05.g.lo = N3.frac (-901818530503) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-901818530503 : Int) * 1099511627776 = (-901818530503 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.lo))) = q11EdgeS000G021082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P05.g.hi = N3.frac (-450909265251) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-901818530502 : Int) * 549755813888 = (-450909265251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P05AtanValue.hi))) = q11EdgeS000G021082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P05.l.lo = N3.frac (936855199345) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936855199345 : Int) * 2199023255552 = (936855199345 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.lo) = q11EdgeS000G021082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P05.l.hi = N3.frac (468427599673) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (468427599673 : Int) * 1099511627776 = (468427599673 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P05LogValue.hi) = q11EdgeS000G021082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P05.a.lo = N3.frac (1699994086423) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699994086423 : Int) * 1099511627776 = (1699994086423 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G021082P05AtanValue.lo = q11EdgeS000G021082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P05.a.hi = N3.frac (1699994086425) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699994086425 : Int) * 1099511627776 = (1699994086425 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G021082P05AtanValue.hi = q11EdgeS000G021082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P05_exact : edge (q11EdgeS000G021082X - pinnedEdge 5) q11EdgeS000G021082Y = q11EdgeS000G021082P05 := by
  rw [q11EdgeS000G021082P05U_exact]
  exact q11EdgeS000G021082P05AtU_exact

end Li2Lean.P0.Q11Data
end
