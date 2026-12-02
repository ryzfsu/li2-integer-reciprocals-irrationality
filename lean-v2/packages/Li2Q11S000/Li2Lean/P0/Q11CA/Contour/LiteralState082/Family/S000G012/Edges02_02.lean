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
def q11EdgeS000G012082P02U : Rat := ((2382925289181283468181 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082P02LogArgument : Rat := ((5679086146301307880725752154453731639448761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082P02AtanArgument : Rat := ((2382925289181283468181 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082P02U_exact : q11EdgeS000G012082X - pinnedEdge 2 = q11EdgeS000G012082P02U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (16 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (2382925289181283468181 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 2) = N3.frac (2382925289181283468181) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P02U = N3.frac (2382925289181283468181) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382925289181283468181 : Int) * 1250114904365912845000 = (2382925289181283468181 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 2) = q11EdgeS000G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P02LogArgument_exact : q11EdgeS000G012082P02U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P02LogArgument := by
  have hBridge1 : q11EdgeS000G012082P02U = N3.frac (2382925289181283468181) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382925289181283468181 : Int) * (2382925289181283468181 : Int) * (1562787274117795418332975970135994025000000 : Int) = (5678332933819703442645127154453731639448761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082P02U * q11EdgeS000G012082P02U) = N3.frac (5678332933819703442645127154453731639448761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02U ^ 2) = (q11EdgeS000G012082P02U * q11EdgeS000G012082P02U) := pow_two q11EdgeS000G012082P02U
  have hBridge8 : (q11EdgeS000G012082P02U ^ 2) = N3.frac (5678332933819703442645127154453731639448761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5678332933819703442645127154453731639448761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P02U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P02LogArgument = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 = (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P02U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P02AtanArgument_exact : q11EdgeS000G012082P02U / q11EdgeS000G012082Y = q11EdgeS000G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P02U = N3.frac (2382925289181283468181) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382925289181283468181 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (2382925289181283468181 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P02U / q11EdgeS000G012082Y) = N3.frac (2382925289181283468181) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P02AtanArgument = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382925289181283468181 : Int) * 27444716825000000000 = (2382925289181283468181 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P02U / q11EdgeS000G012082Y) = q11EdgeS000G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P02LogK : Int := 2
def q11EdgeS000G012082P02LogDown : Rat := ((499445874401 : Rat) / 549755813888)
def q11EdgeS000G012082P02LogUp : Rat := ((998891748803 : Rat) / 1099511627776)
def q11EdgeS000G012082P02LogY : Rat := ((-50309939487 : Rat) / 1049201688289)
theorem q11EdgeS000G012082P02LogK_exact : logRed q11EdgeS000G012082P02LogArgument = q11EdgeS000G012082P02LogK := by
  have hBridge1 : q11EdgeS000G012082P02LogArgument = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (51208074540444207822145979792347914872841 : Int) * 5679086146301307880725752154453731639448761 + (-186087429503525101740523733345026395144746 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P02LogArgument.num = (5679086146301307880725752154453731639448761 : Int) ∧ q11EdgeS000G012082P02LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (51208074540444207822145979792347914872841) (-186087429503525101740523733345026395144746) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5679086146301307880725752154453731639448761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5679086146301307880725752154453731639448761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5679086146301307880725752154453731639448761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5679086146301307880725752154453731639448761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P02LogArgument / pow2z (2 : Int)) = N3.frac (5679086146301307880725752154453731639448761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6251149096471181673331903880543976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251149096471181673331903880543976099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5679086146301307880725752154453731639448761 : Int) * 3 ≤ (4 : Int) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7967337946980803051150359058814709481653717 rfl
  have hBridge42 : (q11EdgeS000G012082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6251149096471181673331903880543976100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251149096471181673331903880543976099999999 rfl
  have hInt45 : (2 : Int) * 6251149096471181673331903880543976100000000 ≤ (5679086146301307880725752154453731639448761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4534960245961560295513448702273242718346283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5679086146301307880725752154453731639448761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G012082P02LogDown_exact : rdn (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK) = q11EdgeS000G012082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogArgument = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679086146301307880725752154453731639448761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK) = N3.frac (5679086146301307880725752154453731639448761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998891748802 : Int) * 6251149096471181673331903880543976100000000 ≤ (5679086146301307880725752154453731639448761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3741041024550454168619053372288710256385536 rfl
  have hInt18 : (5679086146301307880725752154453731639448761 : Int) * 1099511627776 < ((998891748802 : Int)+1) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510108071920727504712850508255265843614463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK)) = N3.frac (998891748802) 1099511627776 := root129_rdn_cert (998891748802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P02LogDown = N3.frac (499445874401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998891748802 : Int) * 549755813888 = (499445874401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK)) = q11EdgeS000G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P02LogUp_exact : rup (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK) = q11EdgeS000G012082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogArgument = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679086146301307880725752154453731639448761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (5679086146301307880725752154453731639448761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK) = N3.frac (5679086146301307880725752154453731639448761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998891748803 : Int)-1) * 6251149096471181673331903880543976100000000 < (5679086146301307880725752154453731639448761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3741041024550454168619053372288710256385535 rfl
  have hInt18 : (5679086146301307880725752154453731639448761 : Int) * 1099511627776 ≤ (998891748803 : Int) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2510108071920727504712850508255265843614464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK)) = N3.frac (998891748803) 1099511627776 := root129_rup_cert (998891748803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P02LogUp = N3.frac (998891748803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998891748803 : Int) * 1099511627776 = (998891748803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P02LogArgument / pow2z q11EdgeS000G012082P02LogK)) = q11EdgeS000G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P02LogY_exact : logCoordinate q11EdgeS000G012082P02LogDown = q11EdgeS000G012082P02LogY := by
  have hBridge1 : q11EdgeS000G012082P02LogDown = N3.frac (499445874401) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((499445874401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-50309939487 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P02LogDown - (1 : Rat)) = N3.frac (-50309939487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((499445874401 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1049201688289 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P02LogDown + (1 : Rat)) = N3.frac (1049201688289) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50309939487 : Int) * 549755813888 * (1049201688289 : Int) = (-50309939487 : Int) * 549755813888 * (1049201688289 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P02LogDown - (1 : Rat)) / (q11EdgeS000G012082P02LogDown + (1 : Rat))) = N3.frac (-50309939487) (1049201688289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P02LogDown = ((q11EdgeS000G012082P02LogDown - (1 : Rat)) / (q11EdgeS000G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P02LogDown = N3.frac (-50309939487) (1049201688289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt23 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50309939487 : Int) * 1049201688289 = (-50309939487 : Int) * 1049201688289 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P02LogDown = q11EdgeS000G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P02LogH0 : Rat := ((622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932 : Rat) / 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385)
def q11EdgeS000G012082P02LogH1 : Rat := ((566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489 : Rat) / 1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555)
def q11EdgeS000G012082P02LogH2 : Rat := ((102886538757736034879081677057106486347106734676176422509433057020891749472 : Rat) / 513587699781391474408650195670445221108836506774648416639667708317710177985)
def q11EdgeS000G012082P02LogH3 : Rat := ((13353835755416563574681536695838485519816807937975 : Rat) / 93309668855157400332444298705303659285641694698957)
def q11EdgeS000G012082P02LogH4 : Rat := ((12131845819894037533631252 : Rat) / 108981594088140304055004579)
def q11EdgeS000G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P02LogP1 : Rat := ((2531090011185601823169 : Rat) / 1100824182708487919747521)
def q11EdgeS000G012082P02LogP2 : Rat := ((6406416644723529962327336566481656745202561 : Rat) / 1211813881235810393927848035133813756956385645441)
def q11EdgeS000G012082P02LogP3 : Rat := ((16215217176952905153546842800618110355619850386423412815807935809 : Rat) / 1333994025406211621840649858884273301581393524089995887375760281344701761)
def q11EdgeS000G012082P02LogP4 : Rat := ((41042174225790691522696579517781193657443624268513473371428043804490176768888920958721 : Rat) / 1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481)
def q11EdgeS000G012082P02LogP5 : Rat := ((103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849 : Rat) / 1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601)
def q11EdgeS000G012082P02LogP6 : Rat := ((262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481 : Rat) / 1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121)
theorem q11EdgeS000G012082P02LogH6_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 6 0 = q11EdgeS000G012082P02LogH6 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P02LogH5_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 5 1 = q11EdgeS000G012082P02LogH5 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1100824182708487919747521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH6)) = q11EdgeS000G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 5 0 q11EdgeS000G012082P02LogH6 q11EdgeS000G012082P02LogH5 q11EdgeS000G012082P02LogH6_exact hBridge32
theorem q11EdgeS000G012082P02LogH4_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 4 2 = q11EdgeS000G012082P02LogH4 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH4 = N3.frac (12131845819894037533631252) (108981594088140304055004579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12109066009793367117222731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (1 : Int) * (12109066009793367117222731 : Int) = (2531090011185601823169 : Int) * 1100824182708487919747521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH5) = N3.frac (2531090011185601823169) (12109066009793367117222731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12109066009793367117222731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108981594088140304055004579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12109066009793367117222731 + (2531090011185601823169 : Int) * 9) * (108981594088140304055004579 : Int) = (12131845819894037533631252 : Int) * 9 * 12109066009793367117222731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH5)) = N3.frac (12131845819894037533631252) (108981594088140304055004579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108981594088140304055004579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108981594088140304055004579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12131845819894037533631252 : Int) * 108981594088140304055004579 = (12131845819894037533631252 : Int) * 108981594088140304055004579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH5)) = q11EdgeS000G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 4 1 q11EdgeS000G012082P02LogH5 q11EdgeS000G012082P02LogH4 q11EdgeS000G012082P02LogH5_exact hBridge32
theorem q11EdgeS000G012082P02LogH3_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 3 3 = q11EdgeS000G012082P02LogH3 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH3 = N3.frac (13353835755416563574681536695838485519816807937975) (93309668855157400332444298705303659285641694698957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH4 = N3.frac (12131845819894037533631252) (108981594088140304055004579) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108981594088140304055004579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13329952693593914333206328386471951326520242099851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (12131845819894037533631252 : Int) * (13329952693593914333206328386471951326520242099851 : Int) = (3411865974664177353601187052362027613795119732 : Int) * 1100824182708487919747521 * 108981594088140304055004579 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH4) = N3.frac (3411865974664177353601187052362027613795119732) (13329952693593914333206328386471951326520242099851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13329952693593914333206328386471951326520242099851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93309668855157400332444298705303659285641694698957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13329952693593914333206328386471951326520242099851 + (3411865974664177353601187052362027613795119732 : Int) * 7) * (93309668855157400332444298705303659285641694698957 : Int) = (13353835755416563574681536695838485519816807937975 : Int) * 7 * 13329952693593914333206328386471951326520242099851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH4)) = N3.frac (13353835755416563574681536695838485519816807937975) (93309668855157400332444298705303659285641694698957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93309668855157400332444298705303659285641694698957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93309668855157400332444298705303659285641694698957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13353835755416563574681536695838485519816807937975 : Int) * 93309668855157400332444298705303659285641694698957 = (13353835755416563574681536695838485519816807937975 : Int) * 93309668855157400332444298705303659285641694698957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH4)) = q11EdgeS000G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 3 2 q11EdgeS000G012082P02LogH4 q11EdgeS000G012082P02LogH3 q11EdgeS000G012082P02LogH4_exact hBridge32
theorem q11EdgeS000G012082P02LogH2_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 2 4 = q11EdgeS000G012082P02LogH2 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH2 = N3.frac (102886538757736034879081677057106486347106734676176422509433057020891749472) (513587699781391474408650195670445221108836506774648416639667708317710177985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH3 = N3.frac (13353835755416563574681536695838485519816807937975) (93309668855157400332444298705303659285641694698957) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93309668855157400332444298705303659285641694698957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102717539956278294881730039134089044221767301354929683327933541663542035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (13353835755416563574681536695838485519816807937975 : Int) * (102717539956278294881730039134089044221767301354929683327933541663542035597 : Int) = (33799760291547999470327584603488425067886664249347836299903071469942775 : Int) * 1100824182708487919747521 * 93309668855157400332444298705303659285641694698957 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH3) = N3.frac (33799760291547999470327584603488425067886664249347836299903071469942775) (102717539956278294881730039134089044221767301354929683327933541663542035597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102717539956278294881730039134089044221767301354929683327933541663542035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513587699781391474408650195670445221108836506774648416639667708317710177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102717539956278294881730039134089044221767301354929683327933541663542035597 + (33799760291547999470327584603488425067886664249347836299903071469942775 : Int) * 5) * (513587699781391474408650195670445221108836506774648416639667708317710177985 : Int) = (102886538757736034879081677057106486347106734676176422509433057020891749472 : Int) * 5 * 102717539956278294881730039134089044221767301354929683327933541663542035597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH3)) = N3.frac (102886538757736034879081677057106486347106734676176422509433057020891749472) (513587699781391474408650195670445221108836506774648416639667708317710177985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513587699781391474408650195670445221108836506774648416639667708317710177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513587699781391474408650195670445221108836506774648416639667708317710177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102886538757736034879081677057106486347106734676176422509433057020891749472 : Int) * 513587699781391474408650195670445221108836506774648416639667708317710177985 = (102886538757736034879081677057106486347106734676176422509433057020891749472 : Int) * 513587699781391474408650195670445221108836506774648416639667708317710177985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH3)) = q11EdgeS000G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 2 3 q11EdgeS000G012082P02LogH3 q11EdgeS000G012082P02LogH2 q11EdgeS000G012082P02LogH3_exact hBridge32
theorem q11EdgeS000G012082P02LogH1_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 1 5 = q11EdgeS000G012082P02LogH1 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH1 = N3.frac (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489) (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH2 = N3.frac (102886538757736034879081677057106486347106734676176422509433057020891749472) (513587699781391474408650195670445221108836506774648416639667708317710177985) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513587699781391474408650195670445221108836506774648416639667708317710177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (102886538757736034879081677057106486347106734676176422509433057020891749472 : Int) * (565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185 : Int) = (260415090535165956030175014128776637878730777283496079611478260746415350884528368616193193116768 : Int) * 1100824182708487919747521 * 513587699781391474408650195670445221108836506774648416639667708317710177985 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH2) = N3.frac (260415090535165956030175014128776637878730777283496079611478260746415350884528368616193193116768) (565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185 + (260415090535165956030175014128776637878730777283496079611478260746415350884528368616193193116768 : Int) * 3) * (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 : Int) = (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489 : Int) * 3 * 565369759860982529663708676929469671173869227966601132909456026803033009365826553105075293172525185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH2)) = N3.frac (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489) (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489 : Int) * 1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 = (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489 : Int) * 1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH2)) = q11EdgeS000G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 1 4 q11EdgeS000G012082P02LogH2 q11EdgeS000G012082P02LogH1 q11EdgeS000G012082P02LogH2_exact hBridge32
theorem q11EdgeS000G012082P02LogH0_exact : hsum (q11EdgeS000G012082P02LogY ^ 2) 0 6 = q11EdgeS000G012082P02LogH0 := by
  have hBridge1 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt2 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge6 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge8 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P02LogH0 = N3.frac (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932) (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P02LogH1 = N3.frac (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489) (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555) := rfl
  have hInt19 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2531090011185601823169 : Int) * (566151005132588027531799201971856001087505420298451621148290461585272255418480138210923872751875489 : Int) * (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) = (477659717971260648601833386484673242163928613284780729922918859345976072460984930397490459370223234792751543640827801547 : Int) * 1100824182708487919747521 * 1696109279582947588991126030788409013521607683899803398728368080409099028097479659315225879517575555 := rfl
  have hBridge23 : ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH1) = N3.frac (477659717971260648601833386484673242163928613284780729922918859345976072460984930397490459370223234792751543640827801547) (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 + (477659717971260648601833386484673242163928613284780729922918859345976072460984930397490459370223234792751543640827801547 : Int) * 1) * (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) = (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932 : Int) * 1 * 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH1)) = N3.frac (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932) (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932 : Int) * 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 = (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932 : Int) * 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P02LogY ^ 2) * q11EdgeS000G012082P02LogH1)) = q11EdgeS000G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 0 5 q11EdgeS000G012082P02LogH1 q11EdgeS000G012082P02LogH0 q11EdgeS000G012082P02LogH1_exact hBridge32
theorem q11EdgeS000G012082P02LogP0_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P02LogP0 := by
  have hBridge1 : q11EdgeS000G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P02LogP1_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P02LogP1 := by
  have hBridge1 : q11EdgeS000G012082P02LogP1 = N3.frac (2531090011185601823169) (1100824182708487919747521) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2531090011185601823169 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP0 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2531090011185601823169 : Int) * 1100824182708487919747521 = (2531090011185601823169 : Int) * 1100824182708487919747521 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP0 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 0 q11EdgeS000G012082P02LogP0 q11EdgeS000G012082P02LogP1 q11EdgeS000G012082P02LogP0_exact hBridge19
theorem q11EdgeS000G012082P02LogP2_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P02LogP2 := by
  have hBridge1 : q11EdgeS000G012082P02LogP2 = N3.frac (6406416644723529962327336566481656745202561) (1211813881235810393927848035133813756956385645441) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP1 = N3.frac (2531090011185601823169) (1100824182708487919747521) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1211813881235810393927848035133813756956385645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2531090011185601823169 : Int) * (2531090011185601823169 : Int) * (1211813881235810393927848035133813756956385645441 : Int) = (6406416644723529962327336566481656745202561 : Int) * 1100824182708487919747521 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP1 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (6406416644723529962327336566481656745202561) (1211813881235810393927848035133813756956385645441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1211813881235810393927848035133813756956385645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1211813881235810393927848035133813756956385645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6406416644723529962327336566481656745202561 : Int) * 1211813881235810393927848035133813756956385645441 = (6406416644723529962327336566481656745202561 : Int) * 1211813881235810393927848035133813756956385645441 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP1 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 1 q11EdgeS000G012082P02LogP1 q11EdgeS000G012082P02LogP2 q11EdgeS000G012082P02LogP1_exact hBridge19
theorem q11EdgeS000G012082P02LogP3_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P02LogP3 := by
  have hBridge1 : q11EdgeS000G012082P02LogP3 = N3.frac (16215217176952905153546842800618110355619850386423412815807935809) (1333994025406211621840649858884273301581393524089995887375760281344701761) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP2 = N3.frac (6406416644723529962327336566481656745202561) (1211813881235810393927848035133813756956385645441) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1211813881235810393927848035133813756956385645441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1333994025406211621840649858884273301581393524089995887375760281344701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6406416644723529962327336566481656745202561 : Int) * (2531090011185601823169 : Int) * (1333994025406211621840649858884273301581393524089995887375760281344701761 : Int) = (16215217176952905153546842800618110355619850386423412815807935809 : Int) * 1211813881235810393927848035133813756956385645441 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP2 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (16215217176952905153546842800618110355619850386423412815807935809) (1333994025406211621840649858884273301581393524089995887375760281344701761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1333994025406211621840649858884273301581393524089995887375760281344701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1333994025406211621840649858884273301581393524089995887375760281344701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16215217176952905153546842800618110355619850386423412815807935809 : Int) * 1333994025406211621840649858884273301581393524089995887375760281344701761 = (16215217176952905153546842800618110355619850386423412815807935809 : Int) * 1333994025406211621840649858884273301581393524089995887375760281344701761 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP2 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 2 q11EdgeS000G012082P02LogP2 q11EdgeS000G012082P02LogP3 q11EdgeS000G012082P02LogP2_exact hBridge19
theorem q11EdgeS000G012082P02LogP4_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P02LogP4 := by
  have hBridge1 : q11EdgeS000G012082P02LogP4 = N3.frac (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721) (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP3 = N3.frac (16215217176952905153546842800618110355619850386423412815807935809) (1333994025406211621840649858884273301581393524089995887375760281344701761) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1333994025406211621840649858884273301581393524089995887375760281344701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16215217176952905153546842800618110355619850386423412815807935809 : Int) * (2531090011185601823169 : Int) * (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 : Int) = (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721 : Int) * 1333994025406211621840649858884273301581393524089995887375760281344701761 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP3 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721) (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721 : Int) * 1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 = (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721 : Int) * 1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP3 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 3 q11EdgeS000G012082P02LogP3 q11EdgeS000G012082P02LogP4 q11EdgeS000G012082P02LogP3_exact hBridge19
theorem q11EdgeS000G012082P02LogP5_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P02LogP5 := by
  have hBridge1 : q11EdgeS000G012082P02LogP5 = N3.frac (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849) (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP4 = N3.frac (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721) (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41042174225790691522696579517781193657443624268513473371428043804490176768888920958721 : Int) * (2531090011185601823169 : Int) * (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 : Int) = (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849 : Int) * 1468492882755798778347295264751869275776283709004158786777807861826059764586562475597598164084481 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP4 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849) (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849 : Int) * 1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 = (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849 : Int) * 1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP4 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 4 q11EdgeS000G012082P02LogP4 q11EdgeS000G012082P02LogP5 q11EdgeS000G012082P02LogP4_exact hBridge19
theorem q11EdgeS000G012082P02LogP6_exact : (q11EdgeS000G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P02LogP6 := by
  have hBridge1 : q11EdgeS000G012082P02LogP6 = N3.frac (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481) (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121) := rfl
  have hBridge2 : q11EdgeS000G012082P02LogP5 = N3.frac (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849) (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601) := rfl
  have hBridge3 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hInt4 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge8 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge10 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge9.trans hBridge8
  have hInt11 : (1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103881437220237980253006185608524934051712485578114230181407129137993301410567575204044139724314752990406849 : Int) * (2531090011185601823169 : Int) * (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 : Int) = (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481 : Int) * 1616552477472883563598456751597464868468914347121787558496314150876112854492033538653262525126142948711168661099634321601 * 1100824182708487919747521 := rfl
  have hBridge15 : (q11EdgeS000G012082P02LogP5 * (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481) (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481 : Int) * 1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 = (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481 : Int) * 1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 := rfl
  have hBridge19 : (q11EdgeS000G012082P02LogP5 * (q11EdgeS000G012082P02LogY ^ 2)) = q11EdgeS000G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02LogY ^ 2) 5 q11EdgeS000G012082P02LogP5 q11EdgeS000G012082P02LogP6 q11EdgeS000G012082P02LogP5_exact hBridge19
def q11EdgeS000G012082P02LogPositive : QI := ⟨((1418721171627 : Rat) / 1099511627776), ((1418721171629 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P02LogPositive_exact : logPos q11EdgeS000G012082P02LogArgument q11EdgeS000G012082P02LogK = q11EdgeS000G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P02LogArgument q11EdgeS000G012082P02LogK q11EdgeS000G012082P02LogDown q11EdgeS000G012082P02LogUp q11EdgeS000G012082P02LogY q11EdgeS000G012082P02LogH0 q11EdgeS000G012082P02LogP6 q11EdgeS000G012082P02LogPositive
    q11EdgeS000G012082P02LogDown_exact q11EdgeS000G012082P02LogUp_exact q11EdgeS000G012082P02LogY_exact q11EdgeS000G012082P02LogH0_exact q11EdgeS000G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02LogDown = N3.frac (499445874401) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082P02LogUp = N3.frac (998891748803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P02LogY = N3.frac (-50309939487) (1049201688289) := rfl
  have hBridge7 : q11EdgeS000G012082P02LogH0 = N3.frac (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932) (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385) := rfl
  have hBridge8 : q11EdgeS000G012082P02LogP6 = N3.frac (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481) (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (499445874401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499445874400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1049201688289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049201688288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50309939487 : Int) * 1 < (0 : Int) * 1049201688289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50309939486 rfl
  have hBridge16 : q11EdgeS000G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P02LogY) = N3.frac (50309939487) (1049201688289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50309939487) (1049201688289))
  have hInt18 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50309939487 : Int) * (622850363545031432634007682751508647602695952255172990751003866946649425051893897311903562632935258488592686067000041617932 : Int) * (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) = (-31335564099406482175329843537521493718848840976017594347399815230588932031764123808506460200842687247749801115821560121424640494080884 : Int) * 1049201688289 * 622372703827060171985405849365023974360532023641888210021080948087303448979432912381506072173565035253799934523359213816385 := rfl
  have hBridge22 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0) = N3.frac (-31335564099406482175329843537521493718848840976017594347399815230588932031764123808506460200842687247749801115821560121424640494080884) (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31335564099406482175329843537521493718848840976017594347399815230588932031764123808506460200842687247749801115821560121424640494080884 : Int) * (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) = (-62671128198812964350659687075042987437697681952035188694799630461177864063528247617012920401685374495499602231643120242849280988161768 : Int) * 1 * 652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) = N3.frac (-62671128198812964350659687075042987437697681952035188694799630461177864063528247617012920401685374495499602231643120242849280988161768) (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1867096435140494274755372597388520873938313571476570634065843065791078947702557200125115554615232356617187355912096558535235132127765345495056882731641071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50309939487 : Int) * (262933268095748543002691393633965584964699867159539815679012922571973974559065579567358090220247474628734149524108744941464484481 : Int) * (1867096435140494274755372597388520873938313571476570634065843065791078947702557200125115554615232356617187355912096558535235132127765345495056882731641071969 : Int) = (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 1049201688289 * 1779540059819468378006980709455838627001500028346444221383792403707191655825070319169816501834636190164971881892759292499563436267928986036501121 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) = N3.frac (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247) (1867096435140494274755372597388520873938313571476570634065843065791078947702557200125115554615232356617187355912096558535235132127765345495056882731641071969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1049201688289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50309939487 : Int) * (-50309939487 : Int) * (1100824182708487919747521 : Int) = (2531090011185601823169 : Int) * 1049201688289 * 1049201688289 := rfl
  have hBridge37 : (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) = N3.frac (2531090011185601823169) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P02LogY ^ 2) = (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogY) := pow_two q11EdgeS000G012082P02LogY
  have hBridge39 : (q11EdgeS000G012082P02LogY ^ 2) = N3.frac (2531090011185601823169) (1100824182708487919747521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1100824182708487919747521 - (2531090011185601823169 : Int) * 1) * (1100824182708487919747521 : Int) = (1098293092697302317924352 : Int) * 1 * 1100824182708487919747521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2)) = N3.frac (1098293092697302317924352) (1100824182708487919747521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1867096435140494274755372597388520873938313571476570634065843065791078947702557200125115554615232356617187355912096558535235132127765345495056882731641071969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1100824182708487919747521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1862803479724782990997632355735435699489972564885227175354047860205726006218393429884347497662687509921595796410549968295011438626424039727700352078633238528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1098293092697302317924352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 1100824182708487919747521 * (1862803479724782990997632355735435699489972564885227175354047860205726006218393429884347497662687509921595796410549968295011438626424039727700352078633238528 : Int) = (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 1867096435140494274755372597388520873938313571476570634065843065791078947702557200125115554615232356617187355912096558535235132127765345495056882731641071969 * (1098293092697302317924352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))) = N3.frac (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247) (1862803479724782990997632355735435699489972564885227175354047860205726006218393429884347497662687509921595796410549968295011438626424039727700352078633238528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1862803479724782990997632355735435699489972564885227175354047860205726006218393429884347497662687509921595796410549968295011438626424039727700352078633238528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * (931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 : Int) = (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 1 * 1862803479724782990997632355735435699489972564885227175354047860205726006218393429884347497662687509921595796410549968295011438626424039727700352078633238528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2)))) = N3.frac (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247) (931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G012082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G012082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998891748803 : Int) * 549755813888 - (499445874401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998891748802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (499445874401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (998891748802 : Int) = (1 : Int) * 1099511627776 * (499445874401 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) / q11EdgeS000G012082P02LogDown) = N3.frac (1) (998891748802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62671128198812964350659687075042987437697681952035188694799630461177864063528247617012920401685374495499602231643120242849280988161768 : Int) * 931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 - (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265) * (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) = (-34415633606151707246009520372050894469645975143510631544178268001557900705648798278150776655634830250948680164419066416637346023272105846076357477115712767263 : Int) * 652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 * 931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) = N3.frac (-34415633606151707246009520372050894469645975143510631544178268001557900705648798278150776655634830250948680164419066416637346023272105846076357477115712767263) (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34415633606151707246009520372050894469645975143510631544178268001557900705648798278150776655634830250948680164419066416637346023272105846076357477115712767263 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) * (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Int) = (44126053205358161445656810582114801133762177492127964970949959472297686697198657558097659447847766636614435650113440725232480693888403084734877904257813763882833612182461201 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogK : Rat) * L2.lo)) = N3.frac (44126053205358161445656810582114801133762177492127964970949959472297686697198657558097659447847766636614435650113440725232480693888403084734877904257813763882833612182461201) (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62671128198812964350659687075042987437697681952035188694799630461177864063528247617012920401685374495499602231643120242849280988161768 : Int) * 931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 + (13228156807016256920433821291860505607414607347913386701578273950487027062205466815298369159440536950736182853968320805612595571398760601247 : Int) * 652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265) * (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) = (-34415633606151697060328778969533065735603580410921313834930610108250140490377856403139938757425382471204427395205614349776548467665085524377767500070049807073 : Int) * 652994491600341303930678518222639172526030848373318772293922339013931544034673585708488382585009518824226694904546143643754876850815265 * 931401739862391495498816177867717849744986282442613587677023930102863003109196714942173748831343754960797898205274984147505719313212019863850176039316619264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) = N3.frac (-34415633606151697060328778969533065735603580410921313834930610108250140490377856403139938757425382471204427395205614349776548467665085524377767500070049807073) (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998891748802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34415633606151697060328778969533065735603580410921313834930610108250140490377856403139938757425382471204427395205614349776548467665085524377767500070049807073 : Int) * 998891748802 + (1 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) * (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) = (-34415633605792709542134652556372072393286015573441914897016941125724026270137387811778440269021797115326212761836174346307083439994961304126278343703640406753 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 * 998891748802 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) / q11EdgeS000G012082P02LogDown)) = N3.frac (-34415633605792709542134652556372072393286015573441914897016941125724026270137387811778440269021797115326212761836174346307083439994961304126278343703640406753) (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34415633605792709542134652556372072393286015573441914897016941125724026270137387811778440269021797115326212761836174346307083439994961304126278343703640406753 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640) * (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Int) = (44126053205392398134708633926857849184441770390213259636426278433757293525699664532561269229018336495749867053195623300615674374164816647485089480460515868051264382632125679 : Int) * 358589669847020725767044228479071372151819718740406231255654213089602256197040735252736893300067345659907190809030868896789701935586627647582317775136898416640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) / q11EdgeS000G012082P02LogDown)) + ((q11EdgeS000G012082P02LogK : Rat) * L2.hi)) = N3.frac (44126053205392398134708633926857849184441770390213259636426278433757293525699664532561269229018336495749867053195623300615674374164816647485089480460515868051264382632125679) (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418721171627 : Int) * 34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 ≤ (44126053205358161445656810582114801133762177492127964970949959472297686697198657558097659447847766636614435650113440725232480693888403084734877904257813763882833612182461201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12281905680547700057882427731266456849095098252046275052531043446207498409760663776018630092650591999163599397169175532342998983532233511614056719141975074103819029473918976 rfl
  have hInt115 : (44126053205358161445656810582114801133762177492127964970949959472297686697198657558097659447847766636614435650113440725232480693888403084734877904257813763882833612182461201 : Int) * 1099511627776 < ((1418721171627 : Int)+1) * 34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21915870145622336808023737246672326048073988084128330436785344978627921836081386323615244161582515153766392402092954146077039424326293447574625624830888925896180970526081023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogK : Rat) * L2.lo))) = N3.frac (1418721171627) 1099511627776 := root129_rdn_cert (1418721171627 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418721171629 : Int)-1) * 34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 < (44126053205392398134708633926857849184441770390213259636426278433757293525699664532561269229018336495749867053195623300615674374164816647485089480460515868051264382632125679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15727767563408706991201837415830604350697623242348521258240767899479126711531068648113176361938690885111754560306156208118542574522355991457029859020742362780208708299259903 rfl
  have hInt119 : (44126053205392398134708633926857849184441770390213259636426278433757293525699664532561269229018336495749867053195623300615674374164816647485089480460515868051264382632125679 : Int) * 1099511627776 ≤ (1418721171629 : Int) * 34197775826170036865906164977938782897169086336174605489316388424835420245842050099633874254233107152929991799262129678420038407858526959188682343972864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18470008262761329874704327562108178546471463093826084231075620525356293534310981451520697892294416267818237238955973470301495833336170967731652484952121637219791291700740096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) / q11EdgeS000G012082P02LogDown)) + ((q11EdgeS000G012082P02LogK : Rat) * L2.hi))) = N3.frac (1418721171629) 1099511627776 := root129_rup_cert (1418721171629 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P02LogPositive.lo = N3.frac (1418721171627) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G012082P02LogPositive.hi = N3.frac (1418721171629) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418721171627 : Int) * 1099511627776 = (1418721171627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogK : Rat) * L2.lo))) = q11EdgeS000G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418721171629 : Int) * 1099511627776 = (1418721171629 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P02LogY * q11EdgeS000G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P02LogY) * q11EdgeS000G012082P02LogP6) / ((1 : Rat) - (q11EdgeS000G012082P02LogY ^ 2))))) + ((q11EdgeS000G012082P02LogUp - q11EdgeS000G012082P02LogDown) / q11EdgeS000G012082P02LogDown)) + ((q11EdgeS000G012082P02LogK : Rat) * L2.hi))) = q11EdgeS000G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P02LogValue : QI := ⟨((1418721171627 : Rat) / 1099511627776), ((1418721171629 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P02LogValue_exact : logI q11EdgeS000G012082P02LogArgument = q11EdgeS000G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P02LogArgument q11EdgeS000G012082P02LogK q11EdgeS000G012082P02LogPositive q11EdgeS000G012082P02LogValue q11EdgeS000G012082P02LogK_exact q11EdgeS000G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02LogArgument = N3.frac (5679086146301307880725752154453731639448761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (5679086146301307880725752154453731639448761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5679086146301307880725752154453731639448760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P02LogPositive.lo = N3.frac (1418721171627) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082P02LogPositive.hi = N3.frac (1418721171629) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P02LogValue.lo = N3.frac (1418721171627) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082P02LogValue.hi = N3.frac (1418721171629) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418721171627 : Int) * 1099511627776 = (1418721171627 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082P02LogPositive.lo = q11EdgeS000G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418721171629 : Int) * 1099511627776 = (1418721171629 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P02LogPositive.hi = q11EdgeS000G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P02AtanMagnitude : Rat := ((2382925289181283468181 : Rat) / 27444716825000000000)
def q11EdgeS000G012082P02AtanReduced : Rat := ((27444716825000000000 : Rat) / 2382925289181283468181)
def q11EdgeS000G012082P02AtanRatio : Rat := ((27444716825000000000 : Rat) / 2382925289181283468181)
def q11EdgeS000G012082P02AtanDown : Rat := ((3165834175 : Rat) / 274877906944)
def q11EdgeS000G012082P02AtanUp : Rat := ((12663336701 : Rat) / 1099511627776)
def q11EdgeS000G012082P02AtanIndex : Nat := 0
theorem q11EdgeS000G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P02AtanArgument = q11EdgeS000G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P02AtanArgument = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (2382925289181283468181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382925289181283468181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P02AtanMagnitude = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382925289181283468181 : Int) * 27444716825000000000 = (2382925289181283468181 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082P02AtanArgument = q11EdgeS000G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P02AtanMagnitude = q11EdgeS000G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P02AtanMagnitude = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (2382925289181283468181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355480572356283468180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (2382925289181283468181 : Int) = (27444716825000000000 : Int) * 1 * (2382925289181283468181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P02AtanMagnitude) = N3.frac (27444716825000000000) (2382925289181283468181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P02AtanReduced = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hInt14 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 2382925289181283468181 = (27444716825000000000 : Int) * 2382925289181283468181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P02AtanMagnitude) = q11EdgeS000G012082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P02AtanIndex_exact : atIdx q11EdgeS000G012082P02AtanReduced = q11EdgeS000G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P02AtanReduced = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382925289181283468181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382925289181283468180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 2382925289181283468181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163367554581283468180 rfl
  have hBridge13 : q11EdgeS000G012082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P02AtanIndex]
theorem q11EdgeS000G012082P02AtanRatio_exact : (q11EdgeS000G012082P02AtanReduced - (q11EdgeS000G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P02AtanReduced * ((q11EdgeS000G012082P02AtanIndex : Rat) / 4)) = q11EdgeS000G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P02AtanReduced = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 2382925289181283468181) * (2382925289181283468181 : Int) = (27444716825000000000 : Int) * 2382925289181283468181 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P02AtanReduced - ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (2382925289181283468181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382925289181283468181 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P02AtanReduced * ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P02AtanReduced * ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (2382925289181283468181 : Int) = (27444716825000000000 : Int) * 2382925289181283468181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P02AtanReduced - ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P02AtanReduced * ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (2382925289181283468181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P02AtanRatio = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hInt35 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382925289181283468181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 2382925289181283468181 = (27444716825000000000 : Int) * 2382925289181283468181 := rfl
  have hBridge38 : ((q11EdgeS000G012082P02AtanReduced - ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P02AtanReduced * ((q11EdgeS000G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P02AtanDown_exact : rdn q11EdgeS000G012082P02AtanRatio = q11EdgeS000G012082P02AtanDown := by
  have hBridge1 : q11EdgeS000G012082P02AtanRatio = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hInt2 : 0 < (2382925289181283468181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12663336700 : Int) * 2382925289181283468181 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2259664635480260457300 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((12663336700 : Int)+1) * 2382925289181283468181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123260653701023010880 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P02AtanRatio) = N3.frac (12663336700) 1099511627776 := root129_rdn_cert (12663336700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12663336700 : Int) * 274877906944 = (3165834175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P02AtanRatio) = q11EdgeS000G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P02AtanUp_exact : rup q11EdgeS000G012082P02AtanRatio = q11EdgeS000G012082P02AtanUp := by
  have hBridge1 : q11EdgeS000G012082P02AtanRatio = N3.frac (27444716825000000000) (2382925289181283468181) := rfl
  have hInt2 : 0 < (2382925289181283468181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12663336701 : Int)-1) * 2382925289181283468181 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259664635480260457299 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (12663336701 : Int) * 2382925289181283468181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123260653701023010881 rfl
  have hBridge5 : (rup q11EdgeS000G012082P02AtanRatio) = N3.frac (12663336701) 1099511627776 := root129_rup_cert (12663336701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P02AtanUp = N3.frac (12663336701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12663336701 : Int) * 1099511627776 = (12663336701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P02AtanRatio) = q11EdgeS000G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P02AtanH0 : Rat := ((243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799 : Rat) / (99 * 2 ^ 380))
def q11EdgeS000G012082P02AtanH1 : Rat := ((1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153 : Rat) / (99 * 2 ^ 304))
def q11EdgeS000G012082P02AtanH2 : Rat := ((42700509780273268233262667933632049145079152497284803241015604330280019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS000G012082P02AtanH3 : Rat := ((565131782145836729534258309622150647315620892479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G012082P02AtanH4 : Rat := ((831046298430845176234871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P02AtanP1 : Rat := ((10022506023597930625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G012082P02AtanP2 : Rat := ((100450626993056803110154829782312890625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G012082P02AtanP3 : Rat := ((1006767014112100694532252238899927546378109695011962890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G012082P02AtanP4 : Rat := ((10090328463298232038109413420474362391701299243872670744598615088043212890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G012082P02AtanP5 : Rat := ((101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G012082P02AtanP6 : Rat := ((1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G012082P02AtanH6_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 6 0 = q11EdgeS000G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P02AtanH5_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 5 1 = q11EdgeS000G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10022506023597930625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH6)) = q11EdgeS000G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 5 0 q11EdgeS000G012082P02AtanH6 q11EdgeS000G012082P02AtanH5 q11EdgeS000G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1bbc44ec6263e6d7 : q11EdgeS000G012082P02AtanH4 = N3.frac (831046298430845176234871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanH4_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 4 2 = q11EdgeS000G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH4 = N3.frac (831046298430845176234871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1bbc44ec6263e6d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10022506023597930625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-10022506023597930625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH5) = N3.frac (-10022506023597930625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-10022506023597930625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831046298430845176234871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH5)) = N3.frac (831046298430845176234871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831046298430845176234871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831046298430845176234871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH5)) = q11EdgeS000G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 4 1 q11EdgeS000G012082P02AtanH5 q11EdgeS000G012082P02AtanH4 q11EdgeS000G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1fa72674f732b32d : q11EdgeS000G012082P02AtanH3 = N3.frac (565131782145836729534258309622150647315620892479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanH3_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 3 3 = q11EdgeS000G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH3 = N3.frac (565131782145836729534258309622150647315620892479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1fa72674f732b32d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH4 = N3.frac (831046298430845176234871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1bbc44ec6263e6d7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10022506023597930625 : Int) * (831046298430845176234871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-8329166531911909260419182835632384563824375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH4) = N3.frac (-8329166531911909260419182835632384563824375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-8329166531911909260419182835632384563824375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565131782145836729534258309622150647315620892479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH4)) = N3.frac (565131782145836729534258309622150647315620892479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565131782145836729534258309622150647315620892479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565131782145836729534258309622150647315620892479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH4)) = q11EdgeS000G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 3 2 q11EdgeS000G012082P02AtanH4 q11EdgeS000G012082P02AtanH3 q11EdgeS000G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e175d6d926a60f3 : q11EdgeS000G012082P02AtanH2 = N3.frac (42700509780273268233262667933632049145079152497284803241015604330280019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanH2_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 2 4 = q11EdgeS000G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH2 = N3.frac (42700509780273268233262667933632049145079152497284803241015604330280019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e175d6d926a60f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH3 = N3.frac (565131782145836729534258309622150647315620892479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1fa72674f732b32d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10022506023597930625 : Int) * (565131782145836729534258309622150647315620892479 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-809148098669040297976792841409168392416853603892713810502860895625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH3) = N3.frac (-809148098669040297976792841409168392416853603892713810502860895625) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-809148098669040297976792841409168392416853603892713810502860895625 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42700509780273268233262667933632049145079152497284803241015604330280019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH3)) = N3.frac (42700509780273268233262667933632049145079152497284803241015604330280019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42700509780273268233262667933632049145079152497284803241015604330280019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42700509780273268233262667933632049145079152497284803241015604330280019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH3)) = q11EdgeS000G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 2 3 q11EdgeS000G012082P02AtanH3 q11EdgeS000G012082P02AtanH2 q11EdgeS000G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dfbd8ff25d4b2f48 : q11EdgeS000G012082P02AtanH1 = N3.frac (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanH1_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 1 5 = q11EdgeS000G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH1 = N3.frac (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfbd8ff25d4b2f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH2 = N3.frac (42700509780273268233262667933632049145079152497284803241015604330280019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e175d6d926a60f3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10022506023597930625 : Int) * (42700509780273268233262667933632049145079152497284803241015604330280019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-85593223296698235990901413250276713929822375276224064991324125648423771527202295037136375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH2) = N3.frac (-85593223296698235990901413250276713929822375276224064991324125648423771527202295037136375) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-85593223296698235990901413250276713929822375276224064991324125648423771527202295037136375 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH2)) = N3.frac (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH2)) = q11EdgeS000G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 1 4 q11EdgeS000G012082P02AtanH2 q11EdgeS000G012082P02AtanH1 q11EdgeS000G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_15b6b06cbd644b2c : q11EdgeS000G012082P02AtanH0 = N3.frac (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanH0_exact : hsum (-q11EdgeS000G012082P02AtanDown ^ 2) 0 6 = q11EdgeS000G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge8 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (-10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P02AtanH0 = N3.frac (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15b6b06cbd644b2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P02AtanH1 = N3.frac (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dfbd8ff25d4b2f48
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10022506023597930625 : Int) * (1075469402281311955313748422066901392321245489480338116270890833133464902503514578569796678153 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-10778898562559715104348391698132986978585995010502284426704887169728816373362846019953584469334685149409947135625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH1) = N3.frac (-10778898562559715104348391698132986978585995010502284426704887169728816373362846019953584469334685149409947135625) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-10778898562559715104348391698132986978585995010502284426704887169728816373362846019953584469334685149409947135625 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH1)) = N3.frac (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P02AtanDown ^ 2)) * q11EdgeS000G012082P02AtanH1)) = q11EdgeS000G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P02AtanDown ^ 2) 0 5 q11EdgeS000G012082P02AtanH1 q11EdgeS000G012082P02AtanH0 q11EdgeS000G012082P02AtanH1_exact hBridge33
theorem q11EdgeS000G012082P02AtanP0_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c4269776561bbc3 : q11EdgeS000G012082P02AtanP1 = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP1_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP1 = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c4269776561bbc3
  have hBridge2 : q11EdgeS000G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP0 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10022506023597930625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (10022506023597930625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP0 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 0 q11EdgeS000G012082P02AtanP0 q11EdgeS000G012082P02AtanP1 q11EdgeS000G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a6a8fd8b2ec402d2 : q11EdgeS000G012082P02AtanP2 = N3.frac (100450626993056803110154829782312890625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP2_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP2 = N3.frac (100450626993056803110154829782312890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a6a8fd8b2ec402d2
  have hBridge2 : q11EdgeS000G012082P02AtanP1 = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0c4269776561bbc3
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10022506023597930625 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (100450626993056803110154829782312890625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP1 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (100450626993056803110154829782312890625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100450626993056803110154829782312890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (100450626993056803110154829782312890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP1 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 1 q11EdgeS000G012082P02AtanP1 q11EdgeS000G012082P02AtanP2 q11EdgeS000G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c0134938cac2c2ca : q11EdgeS000G012082P02AtanP3 = N3.frac (1006767014112100694532252238899927546378109695011962890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP3_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP3 = N3.frac (1006767014112100694532252238899927546378109695011962890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c0134938cac2c2ca
  have hBridge2 : q11EdgeS000G012082P02AtanP2 = N3.frac (100450626993056803110154829782312890625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a6a8fd8b2ec402d2
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100450626993056803110154829782312890625 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1006767014112100694532252238899927546378109695011962890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP2 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (1006767014112100694532252238899927546378109695011962890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1006767014112100694532252238899927546378109695011962890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1006767014112100694532252238899927546378109695011962890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP2 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 2 q11EdgeS000G012082P02AtanP2 q11EdgeS000G012082P02AtanP3 q11EdgeS000G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0a9229824dce2f4 : q11EdgeS000G012082P02AtanP4 = N3.frac (10090328463298232038109413420474362391701299243872670744598615088043212890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP4_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP4 = N3.frac (10090328463298232038109413420474362391701299243872670744598615088043212890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0a9229824dce2f4
  have hBridge2 : q11EdgeS000G012082P02AtanP3 = N3.frac (1006767014112100694532252238899927546378109695011962890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c0134938cac2c2ca
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1006767014112100694532252238899927546378109695011962890625 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (10090328463298232038109413420474362391701299243872670744598615088043212890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP3 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (10090328463298232038109413420474362391701299243872670744598615088043212890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10090328463298232038109413420474362391701299243872670744598615088043212890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (10090328463298232038109413420474362391701299243872670744598615088043212890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP3 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 3 q11EdgeS000G012082P02AtanP3 q11EdgeS000G012082P02AtanP4 q11EdgeS000G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44dbfb765911427f : q11EdgeS000G012082P02AtanP5 = N3.frac (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP5_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP5 = N3.frac (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44dbfb765911427f
  have hBridge2 : q11EdgeS000G012082P02AtanP4 = N3.frac (10090328463298232038109413420474362391701299243872670744598615088043212890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0a9229824dce2f4
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10090328463298232038109413420474362391701299243872670744598615088043212890625 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP4 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP4 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 4 q11EdgeS000G012082P02AtanP4 q11EdgeS000G012082P02AtanP5 q11EdgeS000G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca74f840b78f9aee : q11EdgeS000G012082P02AtanP6 = N3.frac (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanP6_exact : (q11EdgeS000G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P02AtanP6 = N3.frac (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ca74f840b78f9aee
  have hBridge2 : q11EdgeS000G012082P02AtanP5 = N3.frac (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_44dbfb765911427f
  have hBridge3 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3165834175 : Int) * (3165834175 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (10022506023597930625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P02AtanDown ^ 2) = (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanDown) := pow_two q11EdgeS000G012082P02AtanDown
  have hBridge10 : (q11EdgeS000G012082P02AtanDown ^ 2) = N3.frac (10022506023597930625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101130377803488181451718362983643113972798580189985641053036327876108841774288411045074462890625 : Int) * (10022506023597930625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P02AtanP5 * (q11EdgeS000G012082P02AtanDown ^ 2)) = N3.frac (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P02AtanP5 * (q11EdgeS000G012082P02AtanDown ^ 2)) = q11EdgeS000G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P02AtanDown ^ 2) 5 q11EdgeS000G012082P02AtanP5 q11EdgeS000G012082P02AtanP6 q11EdgeS000G012082P02AtanP5_exact hBridge19
def q11EdgeS000G012082P02AtanSeries : QI := ⟨((758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Rat) / (1287 * 2 ^ 494)), ((758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS000G012082P02AtanShifted : QI := ⟨((758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Rat) / (1287 * 2 ^ 494)), ((758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS000G012082P02AtanPositive : QI := ⟨((9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Rat) / (122737884521484375 * 2 ^ 494)), ((9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS000G012082P02AtanValue : QI := ⟨((857223024675 : Rat) / 549755813888), ((214305756169 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f00c38462e0974ef : q11EdgeS000G012082P02AtanSeries.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bca4e7fff3743ea : q11EdgeS000G012082P02AtanSeries.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanSeries_exact : atser q11EdgeS000G012082P02AtanRatio = q11EdgeS000G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P02AtanRatio q11EdgeS000G012082P02AtanDown q11EdgeS000G012082P02AtanUp q11EdgeS000G012082P02AtanH0 q11EdgeS000G012082P02AtanP6 q11EdgeS000G012082P02AtanSeries
    q11EdgeS000G012082P02AtanDown_exact q11EdgeS000G012082P02AtanUp_exact q11EdgeS000G012082P02AtanH0_exact q11EdgeS000G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02AtanDown = N3.frac (3165834175) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G012082P02AtanUp = N3.frac (12663336701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P02AtanH0 = N3.frac (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_15b6b06cbd644b2c
  have hBridge7 : q11EdgeS000G012082P02AtanP6 = N3.frac (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ca74f840b78f9aee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3165834175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3165834175 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (3165834175 : Int) * (243789134441628280410872212227940477431952300740994448973503360551600674644765627812105818867631080842341600742887799 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (771795973308976352771222291029066853319890830655718050045610608311604266743455009392895080087506277022872826656039582264730825 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) = N3.frac (771795973308976352771222291029066853319890830655718050045610608311604266743455009392895080087506277022872826656039582264730825) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3165834175 : Int) * (1013579820704194759015689992218802728377635820034681259789683391671971334161026288568484907351217329502105712890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) = N3.frac (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat)) = N3.frac (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((771795973308976352771222291029066853319890830655718050045610608311604266743455009392895080087506277022872826656039582264730825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) - ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat))) = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((771795973308976352771222291029066853319890830655718050045610608311604266743455009392895080087506277022872826656039582264730825 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3208825635475712333947760738571769755081161784769943617474232993785037239307321977423521347664192549590002000331878662109375 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (758098314681357568296648720558210128578241182266347050532566532739939424897739336061532028981251260759515150367571435430291287528887677325804571701725 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) + ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat))) = N3.frac (758098314681357568296648720558210128578241182266347050532566532739939424897739336061532028981251260759515150367571435430291287528887677325804571701725) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12663336701 : Int) * 274877906944 - (3165834175 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G012082P02AtanUp - q11EdgeS000G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((758098314681357568296648720558210128578241182266347050532566532739939424897739336061532028981251260759515150367571435430291287528887677325804571701725 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) + ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P02AtanUp - q11EdgeS000G012082P02AtanDown)) = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P02AtanSeries.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f00c38462e0974ef
  have hBridge52 : q11EdgeS000G012082P02AtanSeries.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bca4e7fff3743ea
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) - ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat))) = q11EdgeS000G012082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanH0) + ((q11EdgeS000G012082P02AtanDown * q11EdgeS000G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P02AtanUp - q11EdgeS000G012082P02AtanDown)) = q11EdgeS000G012082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_39102ce1a2703072 : q11EdgeS000G012082P02AtanShifted.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ced1e364b171b1f5 : q11EdgeS000G012082P02AtanShifted.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanShifted_exact : atanS q11EdgeS000G012082P02AtanReduced = q11EdgeS000G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P02AtanReduced q11EdgeS000G012082P02AtanRatio q11EdgeS000G012082P02AtanIndex q11EdgeS000G012082P02AtanSeries q11EdgeS000G012082P02AtanShifted
    q11EdgeS000G012082P02AtanIndex_exact q11EdgeS000G012082P02AtanRatio_exact q11EdgeS000G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02AtanSeries.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f00c38462e0974ef
  have hBridge5 : q11EdgeS000G012082P02AtanSeries.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bca4e7fff3743ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P02AtanSeries.lo) = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P02AtanSeries.hi) = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P02AtanShifted.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39102ce1a2703072
  have hBridge17 : q11EdgeS000G012082P02AtanShifted.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ced1e364b171b1f5
  have hInt18 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P02AtanSeries.lo) = q11EdgeS000G012082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P02AtanSeries.hi) = q11EdgeS000G012082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e91111d59e91793 : q11EdgeS000G012082P02AtanPositive.lo = N3.frac (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a43311e498c18a2 : q11EdgeS000G012082P02AtanPositive.hi = N3.frac (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P02AtanPositive_exact : atanP q11EdgeS000G012082P02AtanMagnitude = q11EdgeS000G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P02AtanMagnitude q11EdgeS000G012082P02AtanReduced q11EdgeS000G012082P02AtanShifted q11EdgeS000G012082P02AtanPositive
    q11EdgeS000G012082P02AtanReduced_exact q11EdgeS000G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02AtanMagnitude = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (2382925289181283468181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2355480572356283468180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P02AtanShifted.lo = N3.frac (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39102ce1a2703072
  have hBridge24 : q11EdgeS000G012082P02AtanShifted.hi = N3.frac (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ced1e364b171b1f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (758098314741225820339429268918976831986360339751987782129659546729205209623850232944856389129782965224706427735680322809956220072917055392750303687133 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Int) * 100000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P02AtanShifted.hi) = N3.frac (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) - (758098314681357568296648085210734304387199060609720813322155026669906040448903076163399259543877877909763620510344597920166468708491611613829474045475 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Int) * 200000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P02AtanShifted.lo) = N3.frac (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P02AtanPositive.lo = N3.frac (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e91111d59e91793
  have hBridge46 : q11EdgeS000G012082P02AtanPositive.hi = N3.frac (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a43311e498c18a2
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P02AtanShifted.hi) = q11EdgeS000G012082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P02AtanShifted.lo) = q11EdgeS000G012082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P02AtanValue_exact : atanI q11EdgeS000G012082P02AtanArgument = q11EdgeS000G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P02AtanArgument q11EdgeS000G012082P02AtanMagnitude q11EdgeS000G012082P02AtanPositive q11EdgeS000G012082P02AtanValue
    q11EdgeS000G012082P02AtanMagnitude_exact q11EdgeS000G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02AtanArgument = N3.frac (2382925289181283468181) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (2382925289181283468181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382925289181283468181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P02AtanPositive.lo = N3.frac (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e91111d59e91793
  have hBridge10 : q11EdgeS000G012082P02AtanPositive.hi = N3.frac (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a43311e498c18a2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1714446049350 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 834367446283338163898617100308227428749208234694509341757473737187336681274874104275360757209363194259732509222829587433797244098012599560228111967340711185150377984 rfl
  have hInt13 : (9788597888588250682276034555957805959907807664286869464044374477950707157692295823961052773907702295812684547128447763451848294974820390343294698831310081543021934259 : Int) * 1099511627776 < ((1714446049350 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5443273779117727463895313578978967939217113342820831081923362211309309299757998322435317296919877691494481960079124043295017669494556186672889788832659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P02AtanPositive.lo) = N3.frac (1714446049350) 1099511627776 := root129_rdn_cert (1714446049350 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1714446049352 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 834367480795102396582343017306386149952907497740842502851426904630076843309141402240993905003493654898490768998635792347374838995575093918178583009460923726810841087 rfl
  have hInt17 : (9788597888593960163741556404635112127241948795872990019666049702329534772398337633859238321011229493574265167397237709954612072796605717329004434795457656003972680013 : Int) * 1099511627776 ≤ (1714446049352 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5443273744605963231211587661980809218013414079774497920829409043866569137723731024469684149125747230855723700303317838381440074596993692314939317790539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS000G012082P02AtanPositive.hi) = N3.frac (1714446049352) 1099511627776 := root129_rup_cert (1714446049352 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P02AtanValue.lo = N3.frac (857223024675) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P02AtanValue.hi = N3.frac (214305756169) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714446049350 : Int) * 549755813888 = (857223024675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P02AtanPositive.lo) = q11EdgeS000G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714446049352 : Int) * 137438953472 = (214305756169 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P02AtanPositive.hi) = q11EdgeS000G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P02 : EV := ⟨⟨((-44128358475 : Rat) / 68719476736), ((-706053735597 : Rat) / 1099511627776)⟩, ⟨((1418721171627 : Rat) / 2199023255552), ((1418721171629 : Rat) / 2199023255552)⟩, ⟨((857223024675 : Rat) / 549755813888), ((214305756169 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G012082P02AtU_exact : edge q11EdgeS000G012082P02U q11EdgeS000G012082Y = q11EdgeS000G012082P02 := by
  refine q11Edge082_exact q11EdgeS000G012082P02U q11EdgeS000G012082Y q11EdgeS000G012082P02LogArgument q11EdgeS000G012082P02AtanArgument q11EdgeS000G012082P02LogValue q11EdgeS000G012082P02AtanValue q11EdgeS000G012082P02
    q11EdgeS000G012082P02LogArgument_exact q11EdgeS000G012082P02AtanArgument_exact q11EdgeS000G012082P02LogValue_exact q11EdgeS000G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P02U = N3.frac (2382925289181283468181) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (2382925289181283468181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382925289181283468181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P02LogValue.lo = N3.frac (1418721171627) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082P02LogValue.hi = N3.frac (1418721171629) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418721171627 : Int) * (2199023255552 : Int) = (1418721171627 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) = N3.frac (1418721171627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418721171629 : Int) * (2199023255552 : Int) = (1418721171629 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) = N3.frac (1418721171629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P02AtanValue.lo = N3.frac (857223024675) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P02AtanValue.hi = N3.frac (214305756169) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418721171627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780302083925 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780302083925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8458559220962482469748290355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382925289181283468181 : Int) * (-780302083925 : Int) * (8458559220962482469748290355200 : Int) = (-5721235596879196145623956089509 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-5721235596879196145623956089509) (8458559220962482469748290355200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (857223024675 : Int) * (2147681052197505314584526848 : Int) = (73519509900235508302734375 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.lo) = N3.frac (73519509900235508302734375) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8458559220962482469748290355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109961269872512272106727774617600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5721235596879196145623956089509 : Int) * 2147681052197505314584526848 + (73519509900235508302734375 : Int) * 8458559220962482469748290355200) * (109961269872512272106727774617600 : Int) = (-70611863852537491868011429163617 : Int) * 8458559220962482469748290355200 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.lo)) = N3.frac (-70611863852537491868011429163617) (109961269872512272106727774617600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418721171629 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780302083923 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780302083923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382925289181283468181 : Int) * (-780302083923 : Int) * (2749031746812806802668194365440000 : Int) = (-1859401568980972896749423162154063 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1859401568980972896749423162154063) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (18514491829288838918832128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (214305756169 : Int) * (18514491829288838918832128 : Int) = (633788878451045457265625 : Int) * 250022980873182569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.hi) = N3.frac (633788878451045457265625) (18514491829288838918832128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18514491829288838918832128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749031746812806802668194365440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1859401568980972896749423162154063 : Int) * 18514491829288838918832128 + (633788878451045457265625 : Int) * 2749031746812806802668194365440000) * (2749031746812806802668194365440000 : Int) = (-1765296596308561667254623162154063 : Int) * 2749031746812806802668194365440000 * 18514491829288838918832128 := rfl
  have hBridge77 : ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.hi)) = N3.frac (-1765296596308561667254623162154063) (2749031746812806802668194365440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109961269872512272106727774617600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-706053735600 : Int) * 109961269872512272106727774617600 ≤ (-70611863852537491868011429163617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6233365933217737170695600734208 rfl
  have hInt80 : (-70611863852537491868011429163617 : Int) * 1099511627776 < ((-706053735600 : Int)+1) * 109961269872512272106727774617600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103727903939294534936032173883391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.lo))) = N3.frac (-706053735600) 1099511627776 := root129_rdn_cert (-706053735600 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749031746812806802668194365440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-706053735597 : Int)-1) * 2749031746812806802668194365440000 < (-1765296596308561667254623162154063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18581922937875338960941311066111 rfl
  have hInt84 : (-1765296596308561667254623162154063 : Int) * 1099511627776 ≤ (-706053735597 : Int) * 2749031746812806802668194365440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2730449823874931463707253054373888 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.hi))) = N3.frac (-706053735597) 1099511627776 := root129_rup_cert (-706053735597 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P02.g.lo = N3.frac (-44128358475) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-706053735600 : Int) * 68719476736 = (-44128358475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.lo))) = q11EdgeS000G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P02.g.hi = N3.frac (-706053735597) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-706053735597 : Int) * 1099511627776 = (-706053735597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P02AtanValue.hi))) = q11EdgeS000G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P02.l.lo = N3.frac (1418721171627) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418721171627 : Int) * 2199023255552 = (1418721171627 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.lo) = q11EdgeS000G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P02.l.hi = N3.frac (1418721171629) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418721171629 : Int) * 2199023255552 = (1418721171629 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P02LogValue.hi) = q11EdgeS000G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P02.a.lo = N3.frac (857223024675) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857223024675 : Int) * 549755813888 = (857223024675 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P02AtanValue.lo = q11EdgeS000G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P02.a.hi = N3.frac (214305756169) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214305756169 : Int) * 137438953472 = (214305756169 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G012082P02AtanValue.hi = q11EdgeS000G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P02_exact : edge (q11EdgeS000G012082X - pinnedEdge 2) q11EdgeS000G012082Y = q11EdgeS000G012082P02 := by
  rw [q11EdgeS000G012082P02U_exact]
  exact q11EdgeS000G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
