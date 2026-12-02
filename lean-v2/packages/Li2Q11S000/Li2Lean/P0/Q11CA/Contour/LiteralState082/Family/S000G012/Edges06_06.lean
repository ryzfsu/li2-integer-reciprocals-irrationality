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
def q11EdgeS000G012082P06U : Rat := ((1757867836998327045681 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082P06LogArgument : Rat := ((3090852544834781341900347122770153460753761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082P06AtanArgument : Rat := ((1757867836998327045681 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082P06U_exact : q11EdgeS000G012082X - pinnedEdge 6 = q11EdgeS000G012082P06U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (32 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (1757867836998327045681 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 6) = N3.frac (1757867836998327045681) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P06U = N3.frac (1757867836998327045681) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757867836998327045681 : Int) * 1250114904365912845000 = (1757867836998327045681 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 6) = q11EdgeS000G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P06LogArgument_exact : q11EdgeS000G012082P06U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P06LogArgument := by
  have hBridge1 : q11EdgeS000G012082P06U = N3.frac (1757867836998327045681) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757867836998327045681 : Int) * (1757867836998327045681 : Int) * (1562787274117795418332975970135994025000000 : Int) = (3090099332353176903819722122770153460753761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082P06U * q11EdgeS000G012082P06U) = N3.frac (3090099332353176903819722122770153460753761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06U ^ 2) = (q11EdgeS000G012082P06U * q11EdgeS000G012082P06U) := pow_two q11EdgeS000G012082P06U
  have hBridge8 : (q11EdgeS000G012082P06U ^ 2) = N3.frac (3090099332353176903819722122770153460753761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3090099332353176903819722122770153460753761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P06U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P06LogArgument = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 = (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P06U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P06AtanArgument_exact : q11EdgeS000G012082P06U / q11EdgeS000G012082Y = q11EdgeS000G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P06U = N3.frac (1757867836998327045681) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757867836998327045681 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (1757867836998327045681 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P06U / q11EdgeS000G012082Y) = N3.frac (1757867836998327045681) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P06AtanArgument = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1757867836998327045681 : Int) * 27444716825000000000 = (1757867836998327045681 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P06U / q11EdgeS000G012082Y) = q11EdgeS000G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P06LogK : Int := 1
def q11EdgeS000G012082P06LogDown : Rat := ((135912144325 : Rat) / 137438953472)
def q11EdgeS000G012082P06LogUp : Rat := ((1087297154601 : Rat) / 1099511627776)
def q11EdgeS000G012082P06LogY : Rat := ((-1526809147 : Rat) / 273351097797)
theorem q11EdgeS000G012082P06LogK_exact : logRed q11EdgeS000G012082P06LogArgument = q11EdgeS000G012082P06LogK := by
  have hBridge1 : q11EdgeS000G012082P06LogArgument = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (570362304615709178358903736487939273167841 : Int) * 3090852544834781341900347122770153460753761 + (-1128052301100588609989937511972407799306885 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P06LogArgument.num = (3090852544834781341900347122770153460753761 : Int) ∧ q11EdgeS000G012082P06LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (570362304615709178358903736487939273167841) (-1128052301100588609989937511972407799306885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3090852544834781341900347122770153460753761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3090852544834781341900347122770153460753761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3090852544834781341900347122770153460753761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3090852544834781341900347122770153460753761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (3090852544834781341900347122770153460753761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125574548235590836665951940271988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125574548235590836665951940271988049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3090852544834781341900347122770153460753761 : Int) * 3 ≤ (4 : Int) * 3125574548235590836665951940271988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3229740558438019320962766392777491817738717 rfl
  have hBridge42 : (q11EdgeS000G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125574548235590836665951940271988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125574548235590836665951940271988049999999 rfl
  have hInt45 : (2 : Int) * 3125574548235590836665951940271988050000000 ≤ (3090852544834781341900347122770153460753761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021408538033162352369137487766484282261283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3090852544834781341900347122770153460753761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G012082P06LogDown_exact : rdn (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK) = q11EdgeS000G012082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogArgument = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090852544834781341900347122770153460753761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK) = N3.frac (3090852544834781341900347122770153460753761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125574548235590836665951940271988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087297154600 : Int) * 3125574548235590836665951940271988050000000 ≤ (3090852544834781341900347122770153460753761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144087057161362778367789092484959024065536 rfl
  have hInt18 : (3090852544834781341900347122770153460753761 : Int) * 1099511627776 < ((1087297154600 : Int)+1) * 3125574548235590836665951940271988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2981487491074228058298162847787029025934463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK)) = N3.frac (1087297154600) 1099511627776 := root129_rdn_cert (1087297154600 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P06LogDown = N3.frac (135912144325) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087297154600 : Int) * 137438953472 = (135912144325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK)) = q11EdgeS000G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P06LogUp_exact : rup (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK) = q11EdgeS000G012082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogArgument = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090852544834781341900347122770153460753761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (3090852544834781341900347122770153460753761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK) = N3.frac (3090852544834781341900347122770153460753761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125574548235590836665951940271988050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087297154601 : Int)-1) * 3125574548235590836665951940271988050000000 < (3090852544834781341900347122770153460753761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144087057161362778367789092484959024065535 rfl
  have hInt18 : (3090852544834781341900347122770153460753761 : Int) * 1099511627776 ≤ (1087297154601 : Int) * 3125574548235590836665951940271988050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2981487491074228058298162847787029025934464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK)) = N3.frac (1087297154601) 1099511627776 := root129_rup_cert (1087297154601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P06LogUp = N3.frac (1087297154601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087297154601 : Int) * 1099511627776 = (1087297154601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P06LogArgument / pow2z q11EdgeS000G012082P06LogK)) = q11EdgeS000G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P06LogY_exact : logCoordinate q11EdgeS000G012082P06LogDown = q11EdgeS000G012082P06LogY := by
  have hBridge1 : q11EdgeS000G012082P06LogDown = N3.frac (135912144325) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135912144325 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1526809147 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P06LogDown - (1 : Rat)) = N3.frac (-1526809147) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135912144325 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (273351097797 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P06LogDown + (1 : Rat)) = N3.frac (273351097797) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1526809147 : Int) * 137438953472 * (273351097797 : Int) = (-1526809147 : Int) * 137438953472 * (273351097797 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P06LogDown - (1 : Rat)) / (q11EdgeS000G012082P06LogDown + (1 : Rat))) = N3.frac (-1526809147) (273351097797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P06LogDown = ((q11EdgeS000G012082P06LogDown - (1 : Rat)) / (q11EdgeS000G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P06LogDown = N3.frac (-1526809147) (273351097797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt23 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1526809147 : Int) * 273351097797 = (-1526809147 : Int) * 273351097797 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P06LogDown = q11EdgeS000G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P06LogH0 : Rat := ((298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196 : Rat) / 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955)
def q11EdgeS000G012082P06LogH1 : Rat := ((1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649 : Rat) / 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995)
def q11EdgeS000G012082P06LogH2 : Rat := ((10707894481350840859454915146033134350641005096551579562710956617817376 : Rat) / 53538279312447655051744413574108543837559277489699122439750130167735555)
def q11EdgeS000G012082P06LogH3 : Rat := ((20472235009642863891288370145268071663018558317 : Rat) / 143302167726849346867215141783117124683209140479)
def q11EdgeS000G012082P06LogH4 : Rat := ((30442593690763626170140 : Rat) / 273976349778358546928433)
def q11EdgeS000G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P06LogP1 : Rat := ((2331146171362867609 : Rat) / 74720822666825058253209)
def q11EdgeS000G012082P06LogP2 : Rat := ((5434242472259756115732223179661376881 : Rat) / 5583201340007117410410979549991576286358797681)
def q11EdgeS000G012082P06LogP3 : Rat := ((12668013533465814759218151455223942902189173909456347529 : Rat) / 417181397239851857546060365512534107825137227192460694335715300008329)
def q11EdgeS000G012082P06LogP4 : Rat := ((29530991247311826217015062403457773771917902997152171636083268776721288161 : Rat) / 31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761)
def q11EdgeS000G012082P06LogP5 : Rat := ((68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049 : Rat) / 2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049)
def q11EdgeS000G012082P06LogP6 : Rat := ((160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841 : Rat) / 174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241)
theorem q11EdgeS000G012082P06LogH6_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 6 0 = q11EdgeS000G012082P06LogH6 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P06LogH5_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 5 1 = q11EdgeS000G012082P06LogH5 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74720822666825058253209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH6)) = q11EdgeS000G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 5 0 q11EdgeS000G012082P06LogH6 q11EdgeS000G012082P06LogH5 q11EdgeS000G012082P06LogH6_exact hBridge32
theorem q11EdgeS000G012082P06LogH4_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 4 2 = q11EdgeS000G012082P06LogH4 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH4 = N3.frac (30442593690763626170140) (273976349778358546928433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (821929049335075640785299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (1 : Int) * (821929049335075640785299 : Int) = (2331146171362867609 : Int) * 74720822666825058253209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH5) = N3.frac (2331146171362867609) (821929049335075640785299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (821929049335075640785299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (273976349778358546928433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 821929049335075640785299 + (2331146171362867609 : Int) * 9) * (273976349778358546928433 : Int) = (30442593690763626170140 : Int) * 9 * 821929049335075640785299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH5)) = N3.frac (30442593690763626170140) (273976349778358546928433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (273976349778358546928433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (273976349778358546928433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30442593690763626170140 : Int) * 273976349778358546928433 = (30442593690763626170140 : Int) * 273976349778358546928433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH5)) = q11EdgeS000G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 4 1 q11EdgeS000G012082P06LogH5 q11EdgeS000G012082P06LogH4 q11EdgeS000G012082P06LogH5_exact hBridge32
theorem q11EdgeS000G012082P06LogH3_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 3 3 = q11EdgeS000G012082P06LogH3 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH3 = N3.frac (20472235009642863891288370145268071663018558317) (143302167726849346867215141783117124683209140479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH4 = N3.frac (30442593690763626170140) (273976349778358546928433) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (273976349778358546928433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20471738246692763838173591683302446383315591497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (30442593690763626170140 : Int) * (20471738246692763838173591683302446383315591497 : Int) = (70966135728579016396923137946468528995260 : Int) * 74720822666825058253209 * 273976349778358546928433 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH4) = N3.frac (70966135728579016396923137946468528995260) (20471738246692763838173591683302446383315591497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20471738246692763838173591683302446383315591497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143302167726849346867215141783117124683209140479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20471738246692763838173591683302446383315591497 + (70966135728579016396923137946468528995260 : Int) * 7) * (143302167726849346867215141783117124683209140479 : Int) = (20472235009642863891288370145268071663018558317 : Int) * 7 * 20471738246692763838173591683302446383315591497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH4)) = N3.frac (20472235009642863891288370145268071663018558317) (143302167726849346867215141783117124683209140479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143302167726849346867215141783117124683209140479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143302167726849346867215141783117124683209140479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20472235009642863891288370145268071663018558317 : Int) * 143302167726849346867215141783117124683209140479 = (20472235009642863891288370145268071663018558317 : Int) * 143302167726849346867215141783117124683209140479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH4)) = q11EdgeS000G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 3 2 q11EdgeS000G012082P06LogH4 q11EdgeS000G012082P06LogH3 q11EdgeS000G012082P06LogH4_exact hBridge32
theorem q11EdgeS000G012082P06LogH2_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 2 4 = q11EdgeS000G012082P06LogH2 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH2 = N3.frac (10707894481350840859454915146033134350641005096551579562710956617817376) (53538279312447655051744413574108543837559277489699122439750130167735555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH3 = N3.frac (20472235009642863891288370145268071663018558317) (143302167726849346867215141783117124683209140479) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143302167726849346867215141783117124683209140479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10707655862489531010348882714821708767511855497939824487950026033547111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (20472235009642863891288370145268071663018558317 : Int) * (10707655862489531010348882714821708767511855497939824487950026033547111 : Int) = (47723772261969821206486242285116625829919722351014952186116854053 : Int) * 74720822666825058253209 * 143302167726849346867215141783117124683209140479 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH3) = N3.frac (47723772261969821206486242285116625829919722351014952186116854053) (10707655862489531010348882714821708767511855497939824487950026033547111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10707655862489531010348882714821708767511855497939824487950026033547111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53538279312447655051744413574108543837559277489699122439750130167735555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10707655862489531010348882714821708767511855497939824487950026033547111 + (47723772261969821206486242285116625829919722351014952186116854053 : Int) * 5) * (53538279312447655051744413574108543837559277489699122439750130167735555 : Int) = (10707894481350840859454915146033134350641005096551579562710956617817376 : Int) * 5 * 10707655862489531010348882714821708767511855497939824487950026033547111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH3)) = N3.frac (10707894481350840859454915146033134350641005096551579562710956617817376) (53538279312447655051744413574108543837559277489699122439750130167735555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53538279312447655051744413574108543837559277489699122439750130167735555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53538279312447655051744413574108543837559277489699122439750130167735555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10707894481350840859454915146033134350641005096551579562710956617817376 : Int) * 53538279312447655051744413574108543837559277489699122439750130167735555 = (10707894481350840859454915146033134350641005096551579562710956617817376 : Int) * 53538279312447655051744413574108543837559277489699122439750130167735555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH3)) = q11EdgeS000G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 2 3 q11EdgeS000G012082P06LogH3 q11EdgeS000G012082P06LogH2 q11EdgeS000G012082P06LogH3_exact hBridge32
theorem q11EdgeS000G012082P06LogH1_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 1 5 = q11EdgeS000G012082P06LogH1 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH1 = N3.frac (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649) (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH2 = N3.frac (10707894481350840859454915146033134350641005096551579562710956617817376) (53538279312447655051744413574108543837559277489699122439750130167735555) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53538279312447655051744413574108543837559277489699122439750130167735555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (10707894481350840859454915146033134350641005096551579562710956617817376 : Int) * (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) = (24961667223558591645020749302614957082964279723010569138357986720466276825677414027773984 : Int) * 74720822666825058253209 * 53538279312447655051744413574108543837559277489699122439750130167735555 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH2) = N3.frac (24961667223558591645020749302614957082964279723010569138357986720466276825677414027773984) (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 + (24961667223558591645020749302614957082964279723010569138357986720466276825677414027773984 : Int) * 3) * (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) = (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649 : Int) * 3 * 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH2)) = N3.frac (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649) (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649 : Int) * 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 = (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649 : Int) * 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH2)) = q11EdgeS000G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 1 4 q11EdgeS000G012082P06LogH2 q11EdgeS000G012082P06LogH1 q11EdgeS000G012082P06LogH2_exact hBridge32
theorem q11EdgeS000G012082P06LogH0_exact : hsum (q11EdgeS000G012082P06LogY ^ 2) 0 6 = q11EdgeS000G012082P06LogH0 := by
  have hBridge1 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt2 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge6 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge8 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P06LogH0 = N3.frac (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196) (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P06LogH1 = N3.frac (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649) (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995) := rfl
  have hInt19 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2331146171362867609 : Int) * (1333499719798006838171070682227425342788260280019347353385149697341689031837062977807141822649 : Int) * (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) = (3108582766320580389159580768177606690459080043882070789843066653083234592021118811605216556661475043287544676241 : Int) * 74720822666825058253209 * 4000424274392349838738276984434368183493531947218873028448034018064905696680711901179342145995 := rfl
  have hBridge23 : ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH1) = N3.frac (3108582766320580389159580768177606690459080043882070789843066653083234592021118811605216556661475043287544676241) (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 + (3108582766320580389159580768177606690459080043882070789843066653083234592021118811605216556661475043287544676241 : Int) * 1) * (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) = (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196 : Int) * 1 * 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH1)) = N3.frac (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196) (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196 : Int) * 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 = (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196 : Int) * 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P06LogY ^ 2) * q11EdgeS000G012082P06LogH1)) = q11EdgeS000G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 0 5 q11EdgeS000G012082P06LogH1 q11EdgeS000G012082P06LogH0 q11EdgeS000G012082P06LogH1_exact hBridge32
theorem q11EdgeS000G012082P06LogP0_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P06LogP0 := by
  have hBridge1 : q11EdgeS000G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P06LogP1_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P06LogP1 := by
  have hBridge1 : q11EdgeS000G012082P06LogP1 = N3.frac (2331146171362867609) (74720822666825058253209) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2331146171362867609 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 1 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP0 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2331146171362867609 : Int) * 74720822666825058253209 = (2331146171362867609 : Int) * 74720822666825058253209 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP0 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 0 q11EdgeS000G012082P06LogP0 q11EdgeS000G012082P06LogP1 q11EdgeS000G012082P06LogP0_exact hBridge19
theorem q11EdgeS000G012082P06LogP2_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P06LogP2 := by
  have hBridge1 : q11EdgeS000G012082P06LogP2 = N3.frac (5434242472259756115732223179661376881) (5583201340007117410410979549991576286358797681) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP1 = N3.frac (2331146171362867609) (74720822666825058253209) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5583201340007117410410979549991576286358797681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2331146171362867609 : Int) * (2331146171362867609 : Int) * (5583201340007117410410979549991576286358797681 : Int) = (5434242472259756115732223179661376881 : Int) * 74720822666825058253209 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP1 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (5434242472259756115732223179661376881) (5583201340007117410410979549991576286358797681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5583201340007117410410979549991576286358797681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5583201340007117410410979549991576286358797681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5434242472259756115732223179661376881 : Int) * 5583201340007117410410979549991576286358797681 = (5434242472259756115732223179661376881 : Int) * 5583201340007117410410979549991576286358797681 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP1 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 1 q11EdgeS000G012082P06LogP1 q11EdgeS000G012082P06LogP2 q11EdgeS000G012082P06LogP1_exact hBridge19
theorem q11EdgeS000G012082P06LogP3_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P06LogP3 := by
  have hBridge1 : q11EdgeS000G012082P06LogP3 = N3.frac (12668013533465814759218151455223942902189173909456347529) (417181397239851857546060365512534107825137227192460694335715300008329) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP2 = N3.frac (5434242472259756115732223179661376881) (5583201340007117410410979549991576286358797681) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (5583201340007117410410979549991576286358797681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (417181397239851857546060365512534107825137227192460694335715300008329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5434242472259756115732223179661376881 : Int) * (2331146171362867609 : Int) * (417181397239851857546060365512534107825137227192460694335715300008329 : Int) = (12668013533465814759218151455223942902189173909456347529 : Int) * 5583201340007117410410979549991576286358797681 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP2 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (12668013533465814759218151455223942902189173909456347529) (417181397239851857546060365512534107825137227192460694335715300008329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (417181397239851857546060365512534107825137227192460694335715300008329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (417181397239851857546060365512534107825137227192460694335715300008329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12668013533465814759218151455223942902189173909456347529 : Int) * 417181397239851857546060365512534107825137227192460694335715300008329 = (12668013533465814759218151455223942902189173909456347529 : Int) * 417181397239851857546060365512534107825137227192460694335715300008329 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP2 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 2 q11EdgeS000G012082P06LogP2 q11EdgeS000G012082P06LogP3 q11EdgeS000G012082P06LogP2_exact hBridge19
theorem q11EdgeS000G012082P06LogP4_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P06LogP4 := by
  have hBridge1 : q11EdgeS000G012082P06LogP4 = N3.frac (29530991247311826217015062403457773771917902997152171636083268776721288161) (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP3 = N3.frac (12668013533465814759218151455223942902189173909456347529) (417181397239851857546060365512534107825137227192460694335715300008329) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (417181397239851857546060365512534107825137227192460694335715300008329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12668013533465814759218151455223942902189173909456347529 : Int) * (2331146171362867609 : Int) * (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 : Int) = (29530991247311826217015062403457773771917902997152171636083268776721288161 : Int) * 417181397239851857546060365512534107825137227192460694335715300008329 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP3 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (29530991247311826217015062403457773771917902997152171636083268776721288161) (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29530991247311826217015062403457773771917902997152171636083268776721288161 : Int) * 31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 = (29530991247311826217015062403457773771917902997152171636083268776721288161 : Int) * 31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP3 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 3 q11EdgeS000G012082P06LogP3 q11EdgeS000G012082P06LogP4 q11EdgeS000G012082P06LogP3_exact hBridge19
theorem q11EdgeS000G012082P06LogP5_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P06LogP5 := by
  have hBridge1 : q11EdgeS000G012082P06LogP5 = N3.frac (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049) (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP4 = N3.frac (29530991247311826217015062403457773771917902997152171636083268776721288161) (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29530991247311826217015062403457773771917902997152171636083268776721288161 : Int) * (2331146171362867609 : Int) * (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 : Int) = (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049 : Int) * 31172137203057271470687872605982089741508041147160049572322342997908356078031521307890977761 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP4 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049) (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049 : Int) * 2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 = (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049 : Int) * 2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP4 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 4 q11EdgeS000G012082P06LogP4 q11EdgeS000G012082P06LogP5 q11EdgeS000G012082P06LogP4_exact hBridge19
theorem q11EdgeS000G012082P06LogP6_exact : (q11EdgeS000G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P06LogP6 := by
  have hBridge1 : q11EdgeS000G012082P06LogP6 = N3.frac (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841) (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241) := rfl
  have hBridge2 : q11EdgeS000G012082P06LogP5 = N3.frac (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049) (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049) := rfl
  have hBridge3 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hInt4 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge8 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge10 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge9.trans hBridge8
  have hInt11 : (2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68841057182721317914124047827938417299919162599239469618660859776760838696615990225382077049 : Int) * (2331146171362867609 : Int) * (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 : Int) = (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841 : Int) * 2329207736095582443672635261362378464965272027656045376383570099947627203253512982611527600810560124005301725885049 * 74720822666825058253209 := rfl
  have hBridge15 : (q11EdgeS000G012082P06LogP5 * (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841) (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841 : Int) * 174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 = (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841 : Int) * 174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 := rfl
  have hBridge19 : (q11EdgeS000G012082P06LogP5 * (q11EdgeS000G012082P06LogY ^ 2)) = q11EdgeS000G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06LogY ^ 2) 5 q11EdgeS000G012082P06LogP5 q11EdgeS000G012082P06LogP6 q11EdgeS000G012082P06LogP5_exact hBridge19
def q11EdgeS000G012082P06LogPositive : QI := ⟨((93730069955 : Rat) / 137438953472), ((374920279821 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082P06LogPositive_exact : logPos q11EdgeS000G012082P06LogArgument q11EdgeS000G012082P06LogK = q11EdgeS000G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P06LogArgument q11EdgeS000G012082P06LogK q11EdgeS000G012082P06LogDown q11EdgeS000G012082P06LogUp q11EdgeS000G012082P06LogY q11EdgeS000G012082P06LogH0 q11EdgeS000G012082P06LogP6 q11EdgeS000G012082P06LogPositive
    q11EdgeS000G012082P06LogDown_exact q11EdgeS000G012082P06LogUp_exact q11EdgeS000G012082P06LogY_exact q11EdgeS000G012082P06LogH0_exact q11EdgeS000G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06LogDown = N3.frac (135912144325) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G012082P06LogUp = N3.frac (1087297154601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P06LogY = N3.frac (-1526809147) (273351097797) := rfl
  have hBridge7 : q11EdgeS000G012082P06LogH0 = N3.frac (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196) (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955) := rfl
  have hBridge8 : q11EdgeS000G012082P06LogP6 = N3.frac (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841) (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135912144325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135912144324 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (273351097797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273351097796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1526809147 : Int) * 1 < (0 : Int) * 273351097797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526809146 rfl
  have hBridge16 : q11EdgeS000G012082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P06LogY) = N3.frac (1526809147) (273351097797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1526809147) (273351097797))
  have hInt18 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1526809147 : Int) * (298918101381699400851710684788940080610567035962569705373348005893265240985459520553957647320578544055723675699924196 : Int) * (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) = (-456390891393451983624811464133387479511131095364329375789122785412047275633758889980017042979659362396221385763105889659420812 : Int) * 273351097797 * 298914992798933080271321525208171903003876576882525823302558162826612157750867499435146042104021882580680388155247955 := rfl
  have hBridge22 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0) = N3.frac (-456390891393451983624811464133387479511131095364329375789122785412047275633758889980017042979659362396221385763105889659420812) (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-456390891393451983624811464133387479511131095364329375789122785412047275633758889980017042979659362396221385763105889659420812 : Int) * (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) = (-912781782786903967249622928266774959022262190728658751578245570824094551267517779960034085959318724792442771526211779318841624 : Int) * 1 * 81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) = N3.frac (-912781782786903967249622928266774959022262190728658751578245570824094551267517779960034085959318724792442771526211779318841624) (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47574112041727906062607136298888439224414287390491684420103793690104787293476359497330050649751726837380456533227171380271263801876204053551788053077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1526809147 : Int) * (160478566884073037436510341657946568877232371387609399539280344975115551879442475573948576689055094789224405841 : Int) * (47574112041727906062607136298888439224414287390491684420103793690104787293476359497330050649751726837380456533227171380271263801876204053551788053077 : Int) = (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 273351097797 * 174040318202995075065749823829994834928020808172791420355591372171074417430013272657945368850556571439282971292113172900334345467469372241 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) = N3.frac (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627) (47574112041727906062607136298888439224414287390491684420103793690104787293476359497330050649751726837380456533227171380271263801876204053551788053077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (273351097797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1526809147 : Int) * (-1526809147 : Int) * (74720822666825058253209 : Int) = (2331146171362867609 : Int) * 273351097797 * 273351097797 := rfl
  have hBridge37 : (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) = N3.frac (2331146171362867609) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P06LogY ^ 2) = (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogY) := pow_two q11EdgeS000G012082P06LogY
  have hBridge39 : (q11EdgeS000G012082P06LogY ^ 2) = N3.frac (2331146171362867609) (74720822666825058253209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74720822666825058253209 - (2331146171362867609 : Int) * 1) * (74720822666825058253209 : Int) = (74718491520653695385600 : Int) * 1 * 74720822666825058253209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2)) = N3.frac (74718491520653695385600) (74720822666825058253209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47574112041727906062607136298888439224414287390491684420103793690104787293476359497330050649751726837380456533227171380271263801876204053551788053077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74720822666825058253209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (47572627820794785889029012623266868436643255777026819441375685243110206725901508807571546971813740072992232600906548394856883186654445203176082636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74718491520653695385600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 74720822666825058253209 * (47572627820794785889029012623266868436643255777026819441375685243110206725901508807571546971813740072992232600906548394856883186654445203176082636800 : Int) = (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 47574112041727906062607136298888439224414287390491684420103793690104787293476359497330050649751726837380456533227171380271263801876204053551788053077 * (74718491520653695385600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))) = N3.frac (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627) (47572627820794785889029012623266868436643255777026819441375685243110206725901508807571546971813740072992232600906548394856883186654445203176082636800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (47572627820794785889029012623266868436643255777026819441375685243110206725901508807571546971813740072992232600906548394856883186654445203176082636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * (23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 : Int) = (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 1 * 47572627820794785889029012623266868436643255777026819441375685243110206725901508807571546971813740072992232600906548394856883186654445203176082636800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2)))) = N3.frac (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627) (23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G012082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G012082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G012082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087297154601 : Int) * 137438953472 - (135912144325 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087297154600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135912144325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1087297154600 : Int) = (1 : Int) * 1099511627776 * (135912144325 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) / q11EdgeS000G012082P06LogDown) = N3.frac (1) (1087297154600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-912781782786903967249622928266774959022262190728658751578245570824094551267517779960034085959318724792442771526211779318841624 : Int) * 23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 - (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135) * (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) = (-20460503369211134185038854754986552605336516843113299477823173316429267856556414080597226409286228514681908413655329192806304290954605438497088191599 : Int) * 81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 * 23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) = N3.frac (-20460503369211134185038854754986552605336516843113299477823173316429267856556414080597226409286228514681908413655329192806304290954605438497088191599) (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20460503369211134185038854754986552605336516843113299477823173316429267856556414080597226409286228514681908413655329192806304290954605438497088191599 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) * (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Int) = (23824130271807335365567237118731493013616718084608758411587903316006315947302166868021955151133071525985842328866177221797095016709711586514239818515564136830941837 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogK : Rat) * L2.lo)) = N3.frac (23824130271807335365567237118731493013616718084608758411587903316006315947302166868021955151133071525985842328866177221797095016709711586514239818515564136830941837) (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-912781782786903967249622928266774959022262190728658751578245570824094551267517779960034085959318724792442771526211779318841624 : Int) * 23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 + (245020143816054002174137421403447966599023904679103113679750816505321911991485812966628761796480293511139859873679027627 : Int) * 81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135) * (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) = (-20460503369211134185038854717253450457664200508296136581692186460179586535974534573915600667466654067993093216794499876148339090239067017950517937041 : Int) * 81708741429570707182504461531610198641600264237532905705955517887097909887546573399685448014153965272339615525425104165989255135 * 23786313910397392944514506311633434218321627888513409720687842621555103362950754403785773485906870036496116300453274197428441593327222601588041318400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) = N3.frac (-20460503369211134185038854717253450457664200508296136581692186460179586535974534573915600667466654067993093216794499876148339090239067017950517937041) (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087297154600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20460503369211134185038854717253450457664200508296136581692186460179586535974534573915600667466654067993093216794499876148339090239067017950517937041 : Int) * 1087297154600 + (1 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) * (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) = (-20460503367526639598299687638844895422532892316044600133667407872671118975546557565994156329409793895635175972218091642131148631565544427747837625233 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 * 1087297154600 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) / q11EdgeS000G012082P06LogDown)) = N3.frac (-20460503367526639598299687638844895422532892316044600133667407872671118975546557565994156329409793895635175972218091642131148631565544427747837625233) (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20460503367526639598299687638844895422532892316044600133667407872671118975546557565994156329409793895635175972218091642131148631565544427747837625233 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800) * (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Int) = (23824130271839464550072141165500487467800892460392001090782668994243728999470113118870016007739052260012526841955396630661790691882974432964115470238514044902884723 : Int) * 1831546171100599256727616985995774434810765347415532548492963881859742958947208089091504558414828992810200955134902113201990002686196140322279181516800 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) / q11EdgeS000G012082P06LogDown)) + ((q11EdgeS000G012082P06LogK : Rat) * L2.hi)) = N3.frac (23824130271839464550072141165500487467800892460392001090782668994243728999470113118870016007739052260012526841955396630661790691882974432964115470238514044902884723) (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749840559640 : Int) * 34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 ≤ (23824130271807335365567237118731493013616718084608758411587903316006315947302166868021955151133071525985842328866177221797095016709711586514239818515564136830941837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28793784235402333080330820205172417520448795640873135531369642726061842595636572784112785413672866492384765787228780465570322955957037458811708077917253323049664512 rfl
  have hInt115 : (23824130271807335365567237118731493013616718084608758411587903316006315947302166868021955151133071525985842328866177221797095016709711586514239818515564136830941837 : Int) * 1099511627776 < ((749840559640 : Int)+1) * 34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6140186618414638826857919304329505750935736284624540335576842447349392430669733846813433733338489724240466053570591505598004426821056648287427922082746676950335487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogK : Rat) * L2.lo))) = N3.frac (749840559640) 1099511627776 := root129_rdn_cert (749840559640 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749840559642 : Int)-1) * 34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 < (23824130271839464550072141165500487467800892460392001090782668994243728999470113118870016007739052260012526841955396630661790691882974432964115470238514044902884723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29186225335687846290808806462428716265126136860447639482137841125097595570158079053137365793236710282897144504463434443023578706384863970402084478608737623812866047 rfl
  have hInt119 : (23824130271839464550072141165500487467800892460392001090782668994243728999470113118870016007739052260012526841955396630661790691882974432964115470238514044902884723 : Int) * 1099511627776 ≤ (749840559642 : Int) * 34933970853816971907188739509501923271384531925497675866946485173411235026306306630926219147011356216625231840799371971168327382778094107099136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5747745518129125616379933047073207006258395065050036384808644048313639456148227577788853353774645933728087336335937528144748676393230136697051521391262376187133952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) / q11EdgeS000G012082P06LogDown)) + ((q11EdgeS000G012082P06LogK : Rat) * L2.hi))) = N3.frac (749840559642) 1099511627776 := root129_rup_cert (749840559642 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P06LogPositive.lo = N3.frac (93730069955) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G012082P06LogPositive.hi = N3.frac (374920279821) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749840559640 : Int) * 137438953472 = (93730069955 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogK : Rat) * L2.lo))) = q11EdgeS000G012082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749840559642 : Int) * 549755813888 = (374920279821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P06LogY * q11EdgeS000G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P06LogY) * q11EdgeS000G012082P06LogP6) / ((1 : Rat) - (q11EdgeS000G012082P06LogY ^ 2))))) + ((q11EdgeS000G012082P06LogUp - q11EdgeS000G012082P06LogDown) / q11EdgeS000G012082P06LogDown)) + ((q11EdgeS000G012082P06LogK : Rat) * L2.hi))) = q11EdgeS000G012082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P06LogValue : QI := ⟨((93730069955 : Rat) / 137438953472), ((374920279821 : Rat) / 549755813888)⟩
theorem q11EdgeS000G012082P06LogValue_exact : logI q11EdgeS000G012082P06LogArgument = q11EdgeS000G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P06LogArgument q11EdgeS000G012082P06LogK q11EdgeS000G012082P06LogPositive q11EdgeS000G012082P06LogValue q11EdgeS000G012082P06LogK_exact q11EdgeS000G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06LogArgument = N3.frac (3090852544834781341900347122770153460753761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (3090852544834781341900347122770153460753761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090852544834781341900347122770153460753760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P06LogPositive.lo = N3.frac (93730069955) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G012082P06LogPositive.hi = N3.frac (374920279821) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G012082P06LogValue.lo = N3.frac (93730069955) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G012082P06LogValue.hi = N3.frac (374920279821) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93730069955 : Int) * 137438953472 = (93730069955 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G012082P06LogPositive.lo = q11EdgeS000G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374920279821 : Int) * 549755813888 = (374920279821 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G012082P06LogPositive.hi = q11EdgeS000G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P06AtanMagnitude : Rat := ((1757867836998327045681 : Rat) / 27444716825000000000)
def q11EdgeS000G012082P06AtanReduced : Rat := ((27444716825000000000 : Rat) / 1757867836998327045681)
def q11EdgeS000G012082P06AtanRatio : Rat := ((27444716825000000000 : Rat) / 1757867836998327045681)
def q11EdgeS000G012082P06AtanDown : Rat := ((17166128553 : Rat) / 1099511627776)
def q11EdgeS000G012082P06AtanUp : Rat := ((8583064277 : Rat) / 549755813888)
def q11EdgeS000G012082P06AtanIndex : Nat := 0
theorem q11EdgeS000G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P06AtanArgument = q11EdgeS000G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P06AtanArgument = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (1757867836998327045681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757867836998327045681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P06AtanMagnitude = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757867836998327045681 : Int) * 27444716825000000000 = (1757867836998327045681 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082P06AtanArgument = q11EdgeS000G012082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P06AtanMagnitude = q11EdgeS000G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P06AtanMagnitude = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (1757867836998327045681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730423120173327045680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (1757867836998327045681 : Int) = (27444716825000000000 : Int) * 1 * (1757867836998327045681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P06AtanMagnitude) = N3.frac (27444716825000000000) (1757867836998327045681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P06AtanReduced = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hInt14 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 1757867836998327045681 = (27444716825000000000 : Int) * 1757867836998327045681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P06AtanMagnitude) = q11EdgeS000G012082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P06AtanIndex_exact : atIdx q11EdgeS000G012082P06AtanReduced = q11EdgeS000G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P06AtanReduced = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1757867836998327045681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757867836998327045680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 1757867836998327045681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538310102398327045680 rfl
  have hBridge13 : q11EdgeS000G012082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P06AtanIndex]
theorem q11EdgeS000G012082P06AtanRatio_exact : (q11EdgeS000G012082P06AtanReduced - (q11EdgeS000G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P06AtanReduced * ((q11EdgeS000G012082P06AtanIndex : Rat) / 4)) = q11EdgeS000G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P06AtanReduced = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 1757867836998327045681) * (1757867836998327045681 : Int) = (27444716825000000000 : Int) * 1757867836998327045681 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P06AtanReduced - ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (1757867836998327045681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1757867836998327045681 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P06AtanReduced * ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P06AtanReduced * ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (1757867836998327045681 : Int) = (27444716825000000000 : Int) * 1757867836998327045681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P06AtanReduced - ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P06AtanReduced * ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (1757867836998327045681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P06AtanRatio = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hInt35 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1757867836998327045681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 1757867836998327045681 = (27444716825000000000 : Int) * 1757867836998327045681 := rfl
  have hBridge38 : ((q11EdgeS000G012082P06AtanReduced - ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P06AtanReduced * ((q11EdgeS000G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P06AtanDown_exact : rdn q11EdgeS000G012082P06AtanRatio = q11EdgeS000G012082P06AtanDown := by
  have hBridge1 : q11EdgeS000G012082P06AtanRatio = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hInt2 : 0 < (1757867836998327045681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17166128553 : Int) * 1757867836998327045681 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1009792819103250570407 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((17166128553 : Int)+1) * 1757867836998327045681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748075017895076475273 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P06AtanRatio) = N3.frac (17166128553) 1099511627776 := root129_rdn_cert (17166128553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17166128553 : Int) * 1099511627776 = (17166128553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P06AtanRatio) = q11EdgeS000G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P06AtanUp_exact : rup q11EdgeS000G012082P06AtanRatio = q11EdgeS000G012082P06AtanUp := by
  have hBridge1 : q11EdgeS000G012082P06AtanRatio = N3.frac (27444716825000000000) (1757867836998327045681) := rfl
  have hInt2 : 0 < (1757867836998327045681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17166128554 : Int)-1) * 1757867836998327045681 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009792819103250570406 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (17166128554 : Int) * 1757867836998327045681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748075017895076475274 rfl
  have hBridge5 : (rup q11EdgeS000G012082P06AtanRatio) = N3.frac (17166128554) 1099511627776 := root129_rup_cert (17166128554 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P06AtanUp = N3.frac (8583064277) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17166128554 : Int) * 549755813888 = (8583064277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P06AtanRatio) = q11EdgeS000G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P06AtanH0 : Rat := ((142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G012082P06AtanH1 : Rat := ((117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G012082P06AtanH2 : Rat := ((19431934522859393530155713757489591633139023831872519020819631130786963851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G012082P06AtanH3 : Rat := ((16073470775491658715747348786284169223758096850151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G012082P06AtanH4 : Rat := ((13295531932035437824903655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P06AtanP1 : Rat := ((294675969498121873809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082P06AtanP2 : Rat := ((86833926999658052937650993008989320168481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082P06AtanP3 : Rat := ((25587871623953377845319189580295383315805701276681791301214129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082P06AtanP4 : Rat := ((7540130878181943787500360684633627058253522640411795482847081780357459274225847361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082P06AtanP5 : Rat := ((2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082P06AtanP6 : Rat := ((654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082P06AtanH6_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 6 0 = q11EdgeS000G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P06AtanH5_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 5 1 = q11EdgeS000G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-294675969498121873809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH6)) = q11EdgeS000G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 5 0 q11EdgeS000G012082P06AtanH6 q11EdgeS000G012082P06AtanH5 q11EdgeS000G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f5f26cb1da2e456 : q11EdgeS000G012082P06AtanH4 = N3.frac (13295531932035437824903655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanH4_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 4 2 = q11EdgeS000G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH4 = N3.frac (13295531932035437824903655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f5f26cb1da2e456
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-294675969498121873809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-294675969498121873809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH5) = N3.frac (-294675969498121873809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-294675969498121873809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295531932035437824903655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH5)) = N3.frac (13295531932035437824903655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295531932035437824903655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295531932035437824903655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH5)) = q11EdgeS000G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 4 1 q11EdgeS000G012082P06AtanH5 q11EdgeS000G012082P06AtanH4 q11EdgeS000G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f88b0e17a2f76a2 : q11EdgeS000G012082P06AtanH3 = N3.frac (16073470775491658715747348786284169223758096850151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanH3_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 3 3 = q11EdgeS000G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH3 = N3.frac (16073470775491658715747348786284169223758096850151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f88b0e17a2f76a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH4 = N3.frac (13295531932035437824903655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f5f26cb1da2e456
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-294675969498121873809 : Int) * (13295531932035437824903655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-435319306896197784740624799277713208165874655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH4) = N3.frac (-435319306896197784740624799277713208165874655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-435319306896197784740624799277713208165874655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073470775491658715747348786284169223758096850151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH4)) = N3.frac (16073470775491658715747348786284169223758096850151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073470775491658715747348786284169223758096850151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073470775491658715747348786284169223758096850151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH4)) = q11EdgeS000G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 3 2 q11EdgeS000G012082P06AtanH4 q11EdgeS000G012082P06AtanH3 q11EdgeS000G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_322882d9823ba94a : q11EdgeS000G012082P06AtanH2 = N3.frac (19431934522859393530155713757489591633139023831872519020819631130786963851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanH2_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 2 4 = q11EdgeS000G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH2 = N3.frac (19431934522859393530155713757489591633139023831872519020819631130786963851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_322882d9823ba94a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH3 = N3.frac (16073470775491658715747348786284169223758096850151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f88b0e17a2f76a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-294675969498121873809 : Int) * (16073470775491658715747348786284169223758096850151 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-676637940566819052111750136502408192659806751857903703607416686370737 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH3) = N3.frac (-676637940566819052111750136502408192659806751857903703607416686370737) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-676637940566819052111750136502408192659806751857903703607416686370737 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431934522859393530155713757489591633139023831872519020819631130786963851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH3)) = N3.frac (19431934522859393530155713757489591633139023831872519020819631130786963851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431934522859393530155713757489591633139023831872519020819631130786963851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431934522859393530155713757489591633139023831872519020819631130786963851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH3)) = q11EdgeS000G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 2 3 q11EdgeS000G012082P06AtanH3 q11EdgeS000G012082P06AtanH2 q11EdgeS000G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b2efb8a0a401c021 : q11EdgeS000G012082P06AtanH1 = N3.frac (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanH1_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 1 5 = q11EdgeS000G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH1 = N3.frac (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2efb8a0a401c021
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH2 = N3.frac (19431934522859393530155713757489591633139023831872519020819631130786963851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_322882d9823ba94a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-294675969498121873809 : Int) * (19431934522859393530155713757489591633139023831872519020819631130786963851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-5726124144747616075511483122253371906338089951484546678664402529550882847241188601250066678459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH2) = N3.frac (-5726124144747616075511483122253371906338089951484546678664402529550882847241188601250066678459) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-5726124144747616075511483122253371906338089951484546678664402529550882847241188601250066678459 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH2)) = N3.frac (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH2)) = q11EdgeS000G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 1 4 q11EdgeS000G012082P06AtanH2 q11EdgeS000G012082P06AtanH1 q11EdgeS000G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_014e89fdfea6e770 : q11EdgeS000G012082P06AtanH0 = N3.frac (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanH0_exact : hsum (-q11EdgeS000G012082P06AtanDown ^ 2) 0 6 = q11EdgeS000G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge8 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (-294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P06AtanH0 = N3.frac (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_014e89fdfea6e770
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P06AtanH1 = N3.frac (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2efb8a0a401c021
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-294675969498121873809 : Int) * (117462108603215811683499659389958606187429734459761448707051295222633432269393506685459164581476303 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-11537753577315433820982301080302575443436565124790432399071269564510469624386005244801679454371765623979769433963282709 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH1) = N3.frac (-11537753577315433820982301080302575443436565124790432399071269564510469624386005244801679454371765623979769433963282709) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-11537753577315433820982301080302575443436565124790432399071269564510469624386005244801679454371765623979769433963282709 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH1)) = N3.frac (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P06AtanDown ^ 2)) * q11EdgeS000G012082P06AtanH1)) = q11EdgeS000G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P06AtanDown ^ 2) 0 5 q11EdgeS000G012082P06AtanH1 q11EdgeS000G012082P06AtanH0 q11EdgeS000G012082P06AtanH1_exact hBridge33
theorem q11EdgeS000G012082P06AtanP0_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_59e4adc778c180bb : q11EdgeS000G012082P06AtanP1 = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP1_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP1 = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59e4adc778c180bb
  have hBridge2 : q11EdgeS000G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP0 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294675969498121873809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (294675969498121873809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP0 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 0 q11EdgeS000G012082P06AtanP0 q11EdgeS000G012082P06AtanP1 q11EdgeS000G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_045d80788a02b1e5 : q11EdgeS000G012082P06AtanP2 = N3.frac (86833926999658052937650993008989320168481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP2_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP2 = N3.frac (86833926999658052937650993008989320168481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_045d80788a02b1e5
  have hBridge2 : q11EdgeS000G012082P06AtanP1 = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59e4adc778c180bb
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294675969498121873809 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (86833926999658052937650993008989320168481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP1 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (86833926999658052937650993008989320168481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86833926999658052937650993008989320168481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (86833926999658052937650993008989320168481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP1 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 1 q11EdgeS000G012082P06AtanP1 q11EdgeS000G012082P06AtanP2 q11EdgeS000G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33bf354291456612 : q11EdgeS000G012082P06AtanP3 = N3.frac (25587871623953377845319189580295383315805701276681791301214129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP3_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP3 = N3.frac (25587871623953377845319189580295383315805701276681791301214129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33bf354291456612
  have hBridge2 : q11EdgeS000G012082P06AtanP2 = N3.frac (86833926999658052937650993008989320168481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_045d80788a02b1e5
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86833926999658052937650993008989320168481 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25587871623953377845319189580295383315805701276681791301214129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP2 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (25587871623953377845319189580295383315805701276681791301214129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25587871623953377845319189580295383315805701276681791301214129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25587871623953377845319189580295383315805701276681791301214129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP2 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 2 q11EdgeS000G012082P06AtanP2 q11EdgeS000G012082P06AtanP3 q11EdgeS000G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc8379778357258a : q11EdgeS000G012082P06AtanP4 = N3.frac (7540130878181943787500360684633627058253522640411795482847081780357459274225847361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP4_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP4 = N3.frac (7540130878181943787500360684633627058253522640411795482847081780357459274225847361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc8379778357258a
  have hBridge2 : q11EdgeS000G012082P06AtanP3 = N3.frac (25587871623953377845319189580295383315805701276681791301214129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33bf354291456612
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25587871623953377845319189580295383315805701276681791301214129 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7540130878181943787500360684633627058253522640411795482847081780357459274225847361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP3 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (7540130878181943787500360684633627058253522640411795482847081780357459274225847361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7540130878181943787500360684633627058253522640411795482847081780357459274225847361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7540130878181943787500360684633627058253522640411795482847081780357459274225847361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP3 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 3 q11EdgeS000G012082P06AtanP3 q11EdgeS000G012082P06AtanP4 q11EdgeS000G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c7800dba2b644c9 : q11EdgeS000G012082P06AtanP5 = N3.frac (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP5_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP5 = N3.frac (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c7800dba2b644c9
  have hBridge2 : q11EdgeS000G012082P06AtanP4 = N3.frac (7540130878181943787500360684633627058253522640411795482847081780357459274225847361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc8379778357258a
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7540130878181943787500360684633627058253522640411795482847081780357459274225847361 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP4 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP4 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 4 q11EdgeS000G012082P06AtanP4 q11EdgeS000G012082P06AtanP5 q11EdgeS000G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_207bfcd2d79b5ecc : q11EdgeS000G012082P06AtanP6 = N3.frac (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanP6_exact : (q11EdgeS000G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P06AtanP6 = N3.frac (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_207bfcd2d79b5ecc
  have hBridge2 : q11EdgeS000G012082P06AtanP5 = N3.frac (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c7800dba2b644c9
  have hBridge3 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17166128553 : Int) * (17166128553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (294675969498121873809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P06AtanDown ^ 2) = (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanDown) := pow_two q11EdgeS000G012082P06AtanDown
  have hBridge10 : (q11EdgeS000G012082P06AtanDown ^ 2) = N3.frac (294675969498121873809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2221895376670989365690289427253503639868532654636113489554715575750949772649659679456552074322137668049 : Int) * (294675969498121873809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P06AtanP5 * (q11EdgeS000G012082P06AtanDown ^ 2)) = N3.frac (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P06AtanP5 * (q11EdgeS000G012082P06AtanDown ^ 2)) = q11EdgeS000G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P06AtanDown ^ 2) 5 q11EdgeS000G012082P06AtanP5 q11EdgeS000G012082P06AtanP6 q11EdgeS000G012082P06AtanP5_exact hBridge19
def q11EdgeS000G012082P06AtanSeries : QI := ⟨((38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Rat) / (715 * 2 ^ 520)), ((38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G012082P06AtanShifted : QI := ⟨((38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Rat) / (715 * 2 ^ 520)), ((38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G012082P06AtanPositive : QI := ⟨((72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Rat) / (13637542724609375 * 2 ^ 520)), ((72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G012082P06AtanValue : QI := ⟨((854972046085 : Rat) / 549755813888), ((427486023043 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ad69c2aee8135d91 : q11EdgeS000G012082P06AtanSeries.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e231e498f98025b4 : q11EdgeS000G012082P06AtanSeries.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanSeries_exact : atser q11EdgeS000G012082P06AtanRatio = q11EdgeS000G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P06AtanRatio q11EdgeS000G012082P06AtanDown q11EdgeS000G012082P06AtanUp q11EdgeS000G012082P06AtanH0 q11EdgeS000G012082P06AtanP6 q11EdgeS000G012082P06AtanSeries
    q11EdgeS000G012082P06AtanDown_exact q11EdgeS000G012082P06AtanUp_exact q11EdgeS000G012082P06AtanH0_exact q11EdgeS000G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06AtanDown = N3.frac (17166128553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P06AtanUp = N3.frac (8583064277) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G012082P06AtanH0 = N3.frac (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_014e89fdfea6e770
  have hBridge7 : q11EdgeS000G012082P06AtanP6 = N3.frac (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_207bfcd2d79b5ecc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17166128553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17166128553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (17166128553 : Int) * (142012205541202656997254572159085350512690382040482502773287193340171108741301879699385692750953208963350694689067148852971 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2437799776415343748240036953749873893799907555993605092753426975265942711669730087500195796891822998352749890654381040859286681980963 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) = N3.frac (2437799776415343748240036953749873893799907555993605092753426975265942711669730087500195796891822998352749890654381040859286681980963) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17166128553 : Int) * (654739174243918473958388478193940497982343518164754489271153093261980698550969546627779894316887957547468463180029509228641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) = N3.frac (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat)) = N3.frac (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2437799776415343748240036953749873893799907555993605092753426975265942711669730087500195796891822998352749890654381040859286681980963 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) - ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat))) = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2437799776415343748240036953749873893799907555993605092753426975265942711669730087500195796891822998352749890654381040859286681980963 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11239336833756171102421279389391219853997745957022466196512473273478758778730684060200597306832452798157450238661733737752351275486473 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (38312548205870629465901452790873520519933600493088296699027342554852018804246624141625301018074885195331156245520722686650584255063867002048736235859108613359 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) + ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat))) = N3.frac (38312548205870629465901452790873520519933600493088296699027342554852018804246624141625301018074885195331156245520722686650584255063867002048736235859108613359) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8583064277 : Int) * 1099511627776 - (17166128553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082P06AtanUp - q11EdgeS000G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((38312548205870629465901452790873520519933600493088296699027342554852018804246624141625301018074885195331156245520722686650584255063867002048736235859108613359 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) + ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P06AtanUp - q11EdgeS000G012082P06AtanDown)) = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P06AtanSeries.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad69c2aee8135d91
  have hBridge52 : q11EdgeS000G012082P06AtanSeries.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e231e498f98025b4
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) - ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat))) = q11EdgeS000G012082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanH0) + ((q11EdgeS000G012082P06AtanDown * q11EdgeS000G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P06AtanUp - q11EdgeS000G012082P06AtanDown)) = q11EdgeS000G012082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fab6f865b5cbea1d : q11EdgeS000G012082P06AtanShifted.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc0c7704048e125d : q11EdgeS000G012082P06AtanShifted.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanShifted_exact : atanS q11EdgeS000G012082P06AtanReduced = q11EdgeS000G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P06AtanReduced q11EdgeS000G012082P06AtanRatio q11EdgeS000G012082P06AtanIndex q11EdgeS000G012082P06AtanSeries q11EdgeS000G012082P06AtanShifted
    q11EdgeS000G012082P06AtanIndex_exact q11EdgeS000G012082P06AtanRatio_exact q11EdgeS000G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06AtanSeries.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad69c2aee8135d91
  have hBridge5 : q11EdgeS000G012082P06AtanSeries.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e231e498f98025b4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P06AtanSeries.lo) = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P06AtanSeries.hi) = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P06AtanShifted.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fab6f865b5cbea1d
  have hBridge17 : q11EdgeS000G012082P06AtanShifted.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc0c7704048e125d
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P06AtanSeries.lo) = q11EdgeS000G012082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P06AtanSeries.hi) = q11EdgeS000G012082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01a9c3111281e846 : q11EdgeS000G012082P06AtanPositive.lo = N3.frac (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d7bba2c305f2651 : q11EdgeS000G012082P06AtanPositive.hi = N3.frac (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P06AtanPositive_exact : atanP q11EdgeS000G012082P06AtanMagnitude = q11EdgeS000G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P06AtanMagnitude q11EdgeS000G012082P06AtanReduced q11EdgeS000G012082P06AtanShifted q11EdgeS000G012082P06AtanPositive
    q11EdgeS000G012082P06AtanReduced_exact q11EdgeS000G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06AtanMagnitude = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (1757867836998327045681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730423120173327045680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P06AtanShifted.lo = N3.frac (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fab6f865b5cbea1d
  have hBridge24 : q11EdgeS000G012082P06AtanShifted.hi = N3.frac (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc0c7704048e125d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (38312548208102679679377387236311362539235714401698544371032796927716316030378764934881433436460904059021553004899998942402389990434112304659427359853106089199 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P06AtanShifted.hi) = N3.frac (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (38312548205870629465900216463821807341112334152355463664843402802796746332965007769565218354609224820084534179816971116842786935537614211337583477218805101329 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P06AtanShifted.lo) = N3.frac (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P06AtanPositive.lo = N3.frac (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01a9c3111281e846
  have hBridge46 : q11EdgeS000G012082P06AtanPositive.hi = N3.frac (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7bba2c305f2651
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P06AtanShifted.hi) = q11EdgeS000G012082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P06AtanShifted.lo) = q11EdgeS000G012082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P06AtanValue_exact : atanI q11EdgeS000G012082P06AtanArgument = q11EdgeS000G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P06AtanArgument q11EdgeS000G012082P06AtanMagnitude q11EdgeS000G012082P06AtanPositive q11EdgeS000G012082P06AtanValue
    q11EdgeS000G012082P06AtanMagnitude_exact q11EdgeS000G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06AtanArgument = N3.frac (1757867836998327045681) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (1757867836998327045681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757867836998327045681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P06AtanPositive.lo = N3.frac (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01a9c3111281e846
  have hBridge10 : q11EdgeS000G012082P06AtanPositive.hi = N3.frac (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d7bba2c305f2651
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1709944092170 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11285229459396794084873832882548751503381265895924613597087007875800919799842607106299274571191591118621598710791105083549550434197939636130874615956452789843059503964094464 rfl
  have hInt13 : (72797414321146002714560548123386402639891766568050030277876574259950103196870687275828917244701244366057434855768884365103480786793327737699977488560672261399299812901374989 : Int) * 1099511627776 < ((1709944092170 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35524256233518034656314779782085916373316715362491212892524058687973793488744239028531487749068838328636080872233003931882256334408221484531723328571624010156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P06AtanPositive.lo) = N3.frac (1709944092170) 1099511627776 := root129_rdn_cert (1709944092170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1709944092172 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11285229716760590790236209943225317633024850856320464952978827026095981932225181499231746626132757947111695861022198814178146560700206755385446466775125458188546876477800447 rfl
  have hInt17 : (72797414321188575694025040856196862159538478450215959520622136045150712940307621949111738394950248528504526801088353394388559221003318622997050842064544074003917429088859123 : Int) * 1099511627776 ≤ (1709944092172 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35524255976154237950952402721409350243673130402095361536632239537678731356361664635599015694127671500145983722001910201253660207905954365277151477752951341811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G012082P06AtanPositive.hi) = N3.frac (1709944092172) 1099511627776 := root129_rup_cert (1709944092172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P06AtanValue.lo = N3.frac (854972046085) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P06AtanValue.hi = N3.frac (427486023043) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709944092170 : Int) * 549755813888 = (854972046085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P06AtanPositive.lo) = q11EdgeS000G012082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709944092172 : Int) * 274877906944 = (427486023043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P06AtanPositive.hi) = q11EdgeS000G012082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P06 : EV := ⟨⟨((-245338826427 : Rat) / 274877906944), ((-981355305705 : Rat) / 1099511627776)⟩, ⟨((93730069955 : Rat) / 274877906944), ((374920279821 : Rat) / 1099511627776)⟩, ⟨((854972046085 : Rat) / 549755813888), ((427486023043 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G012082P06AtU_exact : edge q11EdgeS000G012082P06U q11EdgeS000G012082Y = q11EdgeS000G012082P06 := by
  refine q11Edge082_exact q11EdgeS000G012082P06U q11EdgeS000G012082Y q11EdgeS000G012082P06LogArgument q11EdgeS000G012082P06AtanArgument q11EdgeS000G012082P06LogValue q11EdgeS000G012082P06AtanValue q11EdgeS000G012082P06
    q11EdgeS000G012082P06LogArgument_exact q11EdgeS000G012082P06AtanArgument_exact q11EdgeS000G012082P06LogValue_exact q11EdgeS000G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P06U = N3.frac (1757867836998327045681) (1250114904365912845000) := rfl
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
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (1757867836998327045681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757867836998327045681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P06LogValue.lo = N3.frac (93730069955) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G012082P06LogValue.hi = N3.frac (374920279821) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93730069955 : Int) * (274877906944 : Int) = (93730069955 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) = N3.frac (93730069955) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374920279821 : Int) * (1099511627776 : Int) = (374920279821 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) = N3.frac (374920279821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P06AtanValue.lo = N3.frac (854972046085) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P06AtanValue.hi = N3.frac (427486023043) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93730069955 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181147836989 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-181147836989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757867836998327045681 : Int) * (-181147836989 : Int) * (343628968351600850333524295680000 : Int) = (-318433956384778970736731744494509 : Int) * 1250114904365912845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (-318433956384778970736731744494509) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (854972046085 : Int) * (2147681052197505314584526848 : Int) = (73326455306542734000390625 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.lo) = N3.frac (73326455306542734000390625) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-318433956384778970736731744494509 : Int) * 2147681052197505314584526848 + (73326455306542734000390625 : Int) * 343628968351600850333524295680000) * (343628968351600850333524295680000 : Int) = (-306701723535732133296669244494509 : Int) * 343628968351600850333524295680000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.lo)) = N3.frac (-306701723535732133296669244494509) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374920279821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724591347955 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-724591347955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757867836998327045681 : Int) * (-724591347955 : Int) * (274903174681280680266819436544000 : Int) = (-254747165107471603021985730186471 : Int) * 1250114904365912845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (-254747165107471603021985730186471) (274903174681280680266819436544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073840526098752657292263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (427486023043 : Int) * (1073840526098752657292263424 : Int) = (36663227653314249370234375 : Int) * 250022980873182569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.hi) = N3.frac (36663227653314249370234375) (1073840526098752657292263424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073840526098752657292263424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274903174681280680266819436544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-254747165107471603021985730186471 : Int) * 1073840526098752657292263424 + (36663227653314249370234375 : Int) * 274903174681280680266819436544000) * (274903174681280680266819436544000 : Int) = (-245361378828223155183205730186471 : Int) * 274903174681280680266819436544000 * 1073840526098752657292263424 := rfl
  have hBridge77 : ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.hi)) = N3.frac (-245361378828223155183205730186471) (274903174681280680266819436544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343628968351600850333524295680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-981355305708 : Int) * 343628968351600850333524295680000 ≤ (-306701723535732133296669244494509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332341329318678814858066857558016 rfl
  have hInt80 : (-306701723535732133296669244494509 : Int) * 1099511627776 < ((-981355305708 : Int)+1) * 343628968351600850333524295680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11287639032922035475457438121983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.lo))) = N3.frac (-981355305708) 1099511627776 := root129_rdn_cert (-981355305708 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274903174681280680266819436544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-981355305705 : Int)-1) * 274903174681280680266819436544000 < (-245361378828223155183205730186471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114696253575045902722398897045503 rfl
  have hInt84 : (-245361378828223155183205730186471 : Int) * 1099511627776 ≤ (-981355305705 : Int) * 274903174681280680266819436544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160206921106234777544420539498496 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.hi))) = N3.frac (-981355305705) 1099511627776 := root129_rup_cert (-981355305705 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P06.g.lo = N3.frac (-245338826427) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-981355305708 : Int) * 274877906944 = (-245338826427 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.lo))) = q11EdgeS000G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P06.g.hi = N3.frac (-981355305705) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-981355305705 : Int) * 1099511627776 = (-981355305705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P06AtanValue.hi))) = q11EdgeS000G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P06.l.lo = N3.frac (93730069955) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93730069955 : Int) * 274877906944 = (93730069955 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.lo) = q11EdgeS000G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P06.l.hi = N3.frac (374920279821) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374920279821 : Int) * 1099511627776 = (374920279821 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P06LogValue.hi) = q11EdgeS000G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P06.a.lo = N3.frac (854972046085) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854972046085 : Int) * 549755813888 = (854972046085 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P06AtanValue.lo = q11EdgeS000G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P06.a.hi = N3.frac (427486023043) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427486023043 : Int) * 274877906944 = (427486023043 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G012082P06AtanValue.hi = q11EdgeS000G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P06_exact : edge (q11EdgeS000G012082X - pinnedEdge 6) q11EdgeS000G012082Y = q11EdgeS000G012082P06 := by
  rw [q11EdgeS000G012082P06U_exact]
  exact q11EdgeS000G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
