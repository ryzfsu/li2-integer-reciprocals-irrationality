/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082P02U : Rat := ((37082538051344159861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082P02LogArgument : Rat := ((1399032994266253439330702812831923539321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082P02AtanArgument : Rat := ((37082538051344159861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082P02U_exact : q11EdgeS003G011082X - pinnedEdge 2 = q11EdgeS003G011082P02U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (16 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (37082538051344159861 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 2) = N3.frac (37082538051344159861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P02U = N3.frac (37082538051344159861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37082538051344159861 : Int) * 19764773452254445000 = (37082538051344159861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 2) = q11EdgeS003G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P02LogArgument_exact : q11EdgeS003G011082P02U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P02LogArgument := by
  have hBridge1 : q11EdgeS003G011082P02U = N3.frac (37082538051344159861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37082538051344159861 : Int) * (37082538051344159861 : Int) * (390646269618942091866053022258025000000 : Int) = (1375114628329387520883437187831923539321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082P02U * q11EdgeS003G011082P02U) = N3.frac (1375114628329387520883437187831923539321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02U ^ 2) = (q11EdgeS003G011082P02U * q11EdgeS003G011082P02U) := pow_two q11EdgeS003G011082P02U
  have hBridge8 : (q11EdgeS003G011082P02U ^ 2) = N3.frac (1375114628329387520883437187831923539321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1375114628329387520883437187831923539321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P02U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P02LogArgument = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 = (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P02U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P02AtanArgument_exact : q11EdgeS003G011082P02U / q11EdgeS003G011082Y = q11EdgeS003G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P02U = N3.frac (37082538051344159861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37082538051344159861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (37082538051344159861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P02U / q11EdgeS003G011082Y) = N3.frac (37082538051344159861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P02AtanArgument = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37082538051344159861 : Int) * 4890640646875000000 = (37082538051344159861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082P02U / q11EdgeS003G011082Y) = q11EdgeS003G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P02LogK : Int := 2
def q11EdgeS003G011082P02LogDown : Rat := ((984428346351 : Rat) / 1099511627776)
def q11EdgeS003G011082P02LogUp : Rat := ((61526771647 : Rat) / 68719476736)
def q11EdgeS003G011082P02LogY : Rat := ((-115083281425 : Rat) / 2083939974127)
theorem q11EdgeS003G011082P02LogK_exact : logRed q11EdgeS003G011082P02LogArgument = q11EdgeS003G011082P02LogK := by
  have hBridge1 : q11EdgeS003G011082P02LogArgument = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-86087555016704437488837793332016484919 : Int) * 1399032994266253439330702812831923539321 + (308307897017841739788423829480916555356 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P02LogArgument.num = (1399032994266253439330702812831923539321 : Int) ∧ q11EdgeS003G011082P02LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (-86087555016704437488837793332016484919) (308307897017841739788423829480916555356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1399032994266253439330702812831923539321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1399032994266253439330702812831923539321 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1399032994266253439330702812831923539321 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1399032994266253439330702812831923539321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P02LogArgument / pow2z (2 : Int)) = N3.frac (1399032994266253439330702812831923539321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562585078475768367464212089032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562585078475768367464212089032099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1399032994266253439330702812831923539321 : Int) * 3 ≤ (4 : Int) * 1562585078475768367464212089032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053241331104313151864739917632629382037 rfl
  have hBridge42 : (q11EdgeS003G011082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562585078475768367464212089032100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562585078475768367464212089032099999999 rfl
  have hInt45 : (2 : Int) * 1562585078475768367464212089032100000000 ≤ (1399032994266253439330702812831923539321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1071928825847223583063684260431570617963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1399032994266253439330702812831923539321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G011082P02LogDown_exact : rdn (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK) = q11EdgeS003G011082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogArgument = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1399032994266253439330702812831923539321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK) = N3.frac (1399032994266253439330702812831923539321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562585078475768367464212089032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (984428346351 : Int) * 1562585078475768367464212089032100000000 ≤ (1399032994266253439330702812831923539321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1371376216550291731916723859136751780096 rfl
  have hInt18 : (1399032994266253439330702812831923539321 : Int) * 1099511627776 < ((984428346351 : Int)+1) * 1562585078475768367464212089032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191208861925476635547488229895348219903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK)) = N3.frac (984428346351) 1099511627776 := root129_rdn_cert (984428346351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P02LogDown = N3.frac (984428346351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984428346351 : Int) * 1099511627776 = (984428346351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK)) = q11EdgeS003G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P02LogUp_exact : rup (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK) = q11EdgeS003G011082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogArgument = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562585078475768367464212089032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1399032994266253439330702812831923539321 : Int) * 1 * (1562585078475768367464212089032100000000 : Int) = (1399032994266253439330702812831923539321 : Int) * 390646269618942091866053022258025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK) = N3.frac (1399032994266253439330702812831923539321) (1562585078475768367464212089032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562585078475768367464212089032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((984428346352 : Int)-1) * 1562585078475768367464212089032100000000 < (1399032994266253439330702812831923539321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1371376216550291731916723859136751780095 rfl
  have hInt18 : (1399032994266253439330702812831923539321 : Int) * 1099511627776 ≤ (984428346352 : Int) * 1562585078475768367464212089032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191208861925476635547488229895348219904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK)) = N3.frac (984428346352) 1099511627776 := root129_rup_cert (984428346352 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P02LogUp = N3.frac (61526771647) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (984428346352 : Int) * 68719476736 = (61526771647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P02LogArgument / pow2z q11EdgeS003G011082P02LogK)) = q11EdgeS003G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P02LogY_exact : logCoordinate q11EdgeS003G011082P02LogDown = q11EdgeS003G011082P02LogY := by
  have hBridge1 : q11EdgeS003G011082P02LogDown = N3.frac (984428346351) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((984428346351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-115083281425 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P02LogDown - (1 : Rat)) = N3.frac (-115083281425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((984428346351 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2083939974127 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P02LogDown + (1 : Rat)) = N3.frac (2083939974127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115083281425 : Int) * 1099511627776 * (2083939974127 : Int) = (-115083281425 : Int) * 1099511627776 * (2083939974127 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P02LogDown - (1 : Rat)) / (q11EdgeS003G011082P02LogDown + (1 : Rat))) = N3.frac (-115083281425) (2083939974127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P02LogDown = ((q11EdgeS003G011082P02LogDown - (1 : Rat)) / (q11EdgeS003G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P02LogDown = N3.frac (-115083281425) (2083939974127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt23 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115083281425 : Int) * 2083939974127 = (-115083281425 : Int) * 2083939974127 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P02LogDown = q11EdgeS003G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P02LogH0 : Rat := ((153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876 : Rat) / 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251)
def q11EdgeS003G011082P02LogH1 : Rat := ((11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073 : Rat) / 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219)
def q11EdgeS003G011082P02LogH2 : Rat := ((8126315591371099674344268826785953324631361716579156077088457026425429074336 : Rat) / 40543051325835268969292308545264615235555355358072471481139332747475384231055)
def q11EdgeS003G011082P02LogH3 : Rat := ((1871576118999750385021318235267274278682437512758959 : Rat) / 13069953910932156727570746406292116800156290892660213)
def q11EdgeS003G011082P02LogH4 : Rat := ((47890061428380767473809044 : Rat) / 429937775760679701511800771)
def q11EdgeS003G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P02LogP1 : Rat := ((13244161663545750030625 : Rat) / 4342805815764441429412129)
def q11EdgeS003G011082P02LogP2 : Rat := ((175407818170134928835667244954677188437890625 : Rat) / 18859962353437455595340182404461929004554532312641)
def q11EdgeS003G011082P02LogP3 : Rat := ((2323129500895104658160792921526013386176062324539077079504150390625 : Rat) / 81905154193606603978368300091443667142536071430449437335635015651465422689)
def q11EdgeS003G011082P02LogP4 : Rat := ((30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625 : Rat) / 355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881)
def q11EdgeS003G011082P02LogP5 : Rat := ((407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625 : Rat) / 1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649)
def q11EdgeS003G011082P02LogP6 : Rat := ((5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625 : Rat) / 6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721)
theorem q11EdgeS003G011082P02LogH6_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 6 0 = q11EdgeS003G011082P02LogH6 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P02LogH5_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 5 1 = q11EdgeS003G011082P02LogH5 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4342805815764441429412129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH6)) = q11EdgeS003G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 5 0 q11EdgeS003G011082P02LogH6 q11EdgeS003G011082P02LogH5 q11EdgeS003G011082P02LogH6_exact hBridge32
theorem q11EdgeS003G011082P02LogH4_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 4 2 = q11EdgeS003G011082P02LogH4 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH4 = N3.frac (47890061428380767473809044) (429937775760679701511800771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47770863973408855723533419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (1 : Int) * (47770863973408855723533419 : Int) = (13244161663545750030625 : Int) * 4342805815764441429412129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH5) = N3.frac (13244161663545750030625) (47770863973408855723533419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47770863973408855723533419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429937775760679701511800771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47770863973408855723533419 + (13244161663545750030625 : Int) * 9) * (429937775760679701511800771 : Int) = (47890061428380767473809044 : Int) * 9 * 47770863973408855723533419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH5)) = N3.frac (47890061428380767473809044) (429937775760679701511800771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429937775760679701511800771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429937775760679701511800771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47890061428380767473809044 : Int) * 429937775760679701511800771 = (47890061428380767473809044 : Int) * 429937775760679701511800771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH5)) = q11EdgeS003G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 4 1 q11EdgeS003G011082P02LogH5 q11EdgeS003G011082P02LogH4 q11EdgeS003G011082P02LogH5_exact hBridge32
theorem q11EdgeS003G011082P02LogH3_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 3 3 = q11EdgeS003G011082P02LogH3 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH3 = N3.frac (1871576118999750385021318235267274278682437512758959) (13069953910932156727570746406292116800156290892660213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH4 = N3.frac (47890061428380767473809044) (429937775760679701511800771) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429937775760679701511800771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1867136272990308103938678058041730971450898698951459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (47890061428380767473809044 : Int) * (1867136272990308103938678058041730971450898698951459 : Int) = (634263715634611583234311032220472461648401972500 : Int) * 4342805815764441429412129 * 429937775760679701511800771 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH4) = N3.frac (634263715634611583234311032220472461648401972500) (1867136272990308103938678058041730971450898698951459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1867136272990308103938678058041730971450898698951459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13069953910932156727570746406292116800156290892660213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1867136272990308103938678058041730971450898698951459 + (634263715634611583234311032220472461648401972500 : Int) * 7) * (13069953910932156727570746406292116800156290892660213 : Int) = (1871576118999750385021318235267274278682437512758959 : Int) * 7 * 1867136272990308103938678058041730971450898698951459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH4)) = N3.frac (1871576118999750385021318235267274278682437512758959) (13069953910932156727570746406292116800156290892660213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13069953910932156727570746406292116800156290892660213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13069953910932156727570746406292116800156290892660213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1871576118999750385021318235267274278682437512758959 : Int) * 13069953910932156727570746406292116800156290892660213 = (1871576118999750385021318235267274278682437512758959 : Int) * 13069953910932156727570746406292116800156290892660213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH4)) = q11EdgeS003G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 3 2 q11EdgeS003G011082P02LogH4 q11EdgeS003G011082P02LogH3 q11EdgeS003G011082P02LogH4_exact hBridge32
theorem q11EdgeS003G011082P02LogH2_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 2 4 = q11EdgeS003G011082P02LogH2 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH2 = N3.frac (8126315591371099674344268826785953324631361716579156077088457026425429074336) (40543051325835268969292308545264615235555355358072471481139332747475384231055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH3 = N3.frac (1871576118999750385021318235267274278682437512758959) (13069953910932156727570746406292116800156290892660213) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13069953910932156727570746406292116800156290892660213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8108610265167053793858461709052923047111071071614494296227866549495076846211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (1871576118999750385021318235267274278682437512758959 : Int) * (8108610265167053793858461709052923047111071071614494296227866549495076846211 : Int) = (3541065240809176097161423546606055504058128992932356172118095386070445625 : Int) * 4342805815764441429412129 * 13069953910932156727570746406292116800156290892660213 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH3) = N3.frac (3541065240809176097161423546606055504058128992932356172118095386070445625) (8108610265167053793858461709052923047111071071614494296227866549495076846211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8108610265167053793858461709052923047111071071614494296227866549495076846211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40543051325835268969292308545264615235555355358072471481139332747475384231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8108610265167053793858461709052923047111071071614494296227866549495076846211 + (3541065240809176097161423546606055504058128992932356172118095386070445625 : Int) * 5) * (40543051325835268969292308545264615235555355358072471481139332747475384231055 : Int) = (8126315591371099674344268826785953324631361716579156077088457026425429074336 : Int) * 5 * 8108610265167053793858461709052923047111071071614494296227866549495076846211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH3)) = N3.frac (8126315591371099674344268826785953324631361716579156077088457026425429074336) (40543051325835268969292308545264615235555355358072471481139332747475384231055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40543051325835268969292308545264615235555355358072471481139332747475384231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40543051325835268969292308545264615235555355358072471481139332747475384231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8126315591371099674344268826785953324631361716579156077088457026425429074336 : Int) * 40543051325835268969292308545264615235555355358072471481139332747475384231055 = (8126315591371099674344268826785953324631361716579156077088457026425429074336 : Int) * 40543051325835268969292308545264615235555355358072471481139332747475384231055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH3)) = q11EdgeS003G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 2 3 q11EdgeS003G011082P02LogH3 q11EdgeS003G011082P02LogH2 q11EdgeS003G011082P02LogH3_exact hBridge32
theorem q11EdgeS003G011082P02LogH1_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 1 5 = q11EdgeS003G011082P02LogH1 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH1 = N3.frac (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073) (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH2 = N3.frac (8126315591371099674344268826785953324631361716579156077088457026425429074336) (40543051325835268969292308545264615235555355358072471481139332747475384231055) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40543051325835268969292308545264615235555355358072471481139332747475384231055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (8126315591371099674344268826785953324631361716579156077088457026425429074336 : Int) * (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) = (21525247484222245779192268498499564553600348260288183328945388441702865191530420546473127480308000 : Int) * 4342805815764441429412129 * 40543051325835268969292308545264615235555355358072471481139332747475384231055 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH2) = N3.frac (21525247484222245779192268498499564553600348260288183328945388441702865191530420546473127480308000) (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 + (21525247484222245779192268498499564553600348260288183328945388441702865191530420546473127480308000 : Int) * 3) * (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) = (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073 : Int) * 3 * 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH2)) = N3.frac (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073) (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073 : Int) * 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 = (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073 : Int) * 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH2)) = q11EdgeS003G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 1 4 q11EdgeS003G011082P02LogH2 q11EdgeS003G011082P02LogH1 q11EdgeS003G011082P02LogH2_exact hBridge32
theorem q11EdgeS003G011082P02LogH0_exact : hsum (q11EdgeS003G011082P02LogY ^ 2) 0 6 = q11EdgeS003G011082P02LogH0 := by
  have hBridge1 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt2 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge6 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge8 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P02LogH0 = N3.frac (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876) (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P02LogH1 = N3.frac (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073) (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219) := rfl
  have hInt19 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13244161663545750030625 : Int) * (11759565186595799173791360189465145883673857380639155144039310516036834390566330988187875327837339073 : Int) * (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) = (155745582424279307955095948220531686108016568684375797348390380503381368731749556654606392606264262323979468113108259110625 : Int) * 4342805815764441429412129 * 35214119817334730784036503762899938957360771097136600882131095382785394576124401702924206601071093219 := rfl
  have hBridge23 : ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH1) = N3.frac (155745582424279307955095948220531686108016568684375797348390380503381368731749556654606392606264262323979468113108259110625) (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 + (155745582424279307955095948220531686108016568684375797348390380503381368731749556654606392606264262323979468113108259110625 : Int) * 1) * (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) = (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876 : Int) * 1 * 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH1)) = N3.frac (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876) (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876 : Int) * 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 = (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876 : Int) * 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P02LogY ^ 2) * q11EdgeS003G011082P02LogH1)) = q11EdgeS003G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 0 5 q11EdgeS003G011082P02LogH1 q11EdgeS003G011082P02LogH0 q11EdgeS003G011082P02LogH1_exact hBridge32
theorem q11EdgeS003G011082P02LogP0_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P02LogP0 := by
  have hBridge1 : q11EdgeS003G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P02LogP1_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P02LogP1 := by
  have hBridge1 : q11EdgeS003G011082P02LogP1 = N3.frac (13244161663545750030625) (4342805815764441429412129) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13244161663545750030625 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 1 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP0 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13244161663545750030625 : Int) * 4342805815764441429412129 = (13244161663545750030625 : Int) * 4342805815764441429412129 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP0 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 0 q11EdgeS003G011082P02LogP0 q11EdgeS003G011082P02LogP1 q11EdgeS003G011082P02LogP0_exact hBridge19
theorem q11EdgeS003G011082P02LogP2_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P02LogP2 := by
  have hBridge1 : q11EdgeS003G011082P02LogP2 = N3.frac (175407818170134928835667244954677188437890625) (18859962353437455595340182404461929004554532312641) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP1 = N3.frac (13244161663545750030625) (4342805815764441429412129) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18859962353437455595340182404461929004554532312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13244161663545750030625 : Int) * (13244161663545750030625 : Int) * (18859962353437455595340182404461929004554532312641 : Int) = (175407818170134928835667244954677188437890625 : Int) * 4342805815764441429412129 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP1 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (175407818170134928835667244954677188437890625) (18859962353437455595340182404461929004554532312641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18859962353437455595340182404461929004554532312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18859962353437455595340182404461929004554532312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175407818170134928835667244954677188437890625 : Int) * 18859962353437455595340182404461929004554532312641 = (175407818170134928835667244954677188437890625 : Int) * 18859962353437455595340182404461929004554532312641 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP1 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 1 q11EdgeS003G011082P02LogP1 q11EdgeS003G011082P02LogP2 q11EdgeS003G011082P02LogP1_exact hBridge19
theorem q11EdgeS003G011082P02LogP3_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P02LogP3 := by
  have hBridge1 : q11EdgeS003G011082P02LogP3 = N3.frac (2323129500895104658160792921526013386176062324539077079504150390625) (81905154193606603978368300091443667142536071430449437335635015651465422689) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP2 = N3.frac (175407818170134928835667244954677188437890625) (18859962353437455595340182404461929004554532312641) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (18859962353437455595340182404461929004554532312641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81905154193606603978368300091443667142536071430449437335635015651465422689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175407818170134928835667244954677188437890625 : Int) * (13244161663545750030625 : Int) * (81905154193606603978368300091443667142536071430449437335635015651465422689 : Int) = (2323129500895104658160792921526013386176062324539077079504150390625 : Int) * 18859962353437455595340182404461929004554532312641 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP2 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (2323129500895104658160792921526013386176062324539077079504150390625) (81905154193606603978368300091443667142536071430449437335635015651465422689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81905154193606603978368300091443667142536071430449437335635015651465422689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81905154193606603978368300091443667142536071430449437335635015651465422689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2323129500895104658160792921526013386176062324539077079504150390625 : Int) * 81905154193606603978368300091443667142536071430449437335635015651465422689 = (2323129500895104658160792921526013386176062324539077079504150390625 : Int) * 81905154193606603978368300091443667142536071430449437335635015651465422689 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP2 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 2 q11EdgeS003G011082P02LogP2 q11EdgeS003G011082P02LogP3 q11EdgeS003G011082P02LogP2_exact hBridge19
theorem q11EdgeS003G011082P02LogP4_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P02LogP4 := by
  have hBridge1 : q11EdgeS003G011082P02LogP4 = N3.frac (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625) (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP3 = N3.frac (2323129500895104658160792921526013386176062324539077079504150390625) (81905154193606603978368300091443667142536071430449437335635015651465422689) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (81905154193606603978368300091443667142536071430449437335635015651465422689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2323129500895104658160792921526013386176062324539077079504150390625 : Int) * (13244161663545750030625 : Int) * (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 : Int) = (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625 : Int) * 81905154193606603978368300091443667142536071430449437335635015651465422689 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP3 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625) (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625 : Int) * 355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 = (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625 : Int) * 355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP3 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 3 q11EdgeS003G011082P02LogP3 q11EdgeS003G011082P02LogP4 q11EdgeS003G011082P02LogP3_exact hBridge19
theorem q11EdgeS003G011082P02LogP5_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P02LogP5 := by
  have hBridge1 : q11EdgeS003G011082P02LogP5 = N3.frac (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625) (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP4 = N3.frac (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625) (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30767902675207117294245238033060426839514923834198854767029981658050725244873199462890625 : Int) * (13244161663545750030625 : Int) * (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 : Int) = (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625 : Int) * 355698179973078088727641452150504433912735061587238392748798943260458531071963653564890975768394881 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP4 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625) (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625 : Int) * 1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 = (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625 : Int) * 1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP4 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 4 q11EdgeS003G011082P02LogP4 q11EdgeS003G011082P02LogP5 q11EdgeS003G011082P02LogP4_exact hBridge19
theorem q11EdgeS003G011082P02LogP6_exact : (q11EdgeS003G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P02LogP6 := by
  have hBridge1 : q11EdgeS003G011082P02LogP6 = N3.frac (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625) (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721) := rfl
  have hBridge2 : q11EdgeS003G011082P02LogP5 = N3.frac (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625) (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649) := rfl
  have hBridge3 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hInt4 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge8 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge10 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge9.trans hBridge8
  have hInt11 : (1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407495077078684827280448375769320737503122950471402282266661846858595130327670287202761216018223667144775390625 : Int) * (13244161663545750030625 : Int) * (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 : Int) = (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625 : Int) * 1544728124643910492313399780523926633890309904579864515442910998370816442090566536545136320527372892748674123820377762911649 * 4342805815764441429412129 := rfl
  have hBridge15 : (q11EdgeS003G011082P02LogP5 * (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625) (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625 : Int) * 6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 = (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625 : Int) * 6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 := rfl
  have hBridge19 : (q11EdgeS003G011082P02LogP5 * (q11EdgeS003G011082P02LogY ^ 2)) = q11EdgeS003G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02LogY ^ 2) 5 q11EdgeS003G011082P02LogP5 q11EdgeS003G011082P02LogP6 q11EdgeS003G011082P02LogP5_exact hBridge19
def q11EdgeS003G011082P02LogPositive : QI := ⟨((1402684465171 : Rat) / 1099511627776), ((1402684465173 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082P02LogPositive_exact : logPos q11EdgeS003G011082P02LogArgument q11EdgeS003G011082P02LogK = q11EdgeS003G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P02LogArgument q11EdgeS003G011082P02LogK q11EdgeS003G011082P02LogDown q11EdgeS003G011082P02LogUp q11EdgeS003G011082P02LogY q11EdgeS003G011082P02LogH0 q11EdgeS003G011082P02LogP6 q11EdgeS003G011082P02LogPositive
    q11EdgeS003G011082P02LogDown_exact q11EdgeS003G011082P02LogUp_exact q11EdgeS003G011082P02LogY_exact q11EdgeS003G011082P02LogH0_exact q11EdgeS003G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02LogDown = N3.frac (984428346351) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082P02LogUp = N3.frac (61526771647) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G011082P02LogY = N3.frac (-115083281425) (2083939974127) := rfl
  have hBridge7 : q11EdgeS003G011082P02LogH0 = N3.frac (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876) (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251) := rfl
  have hBridge8 : q11EdgeS003G011082P02LogP6 = N3.frac (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625) (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (984428346351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984428346350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2083939974127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083939974126 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115083281425 : Int) * 1 < (0 : Int) * 2083939974127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115083281424 rfl
  have hBridge16 : q11EdgeS003G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082P02LogY) = N3.frac (115083281425) (2083939974127) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115083281425) (2083939974127))
  have hInt18 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115083281425 : Int) * (153083829922171418046981674220089268441248697122090962826196579219214209135697836674623102124816180644442717726330506787363876 : Int) * (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) = (-17617389480550089150192115886088200668646594889316181859376394288657135597322320151789336617636735993498039146391129845173069575586803300 : Int) * 2083939974127 * 152928084339747138739026578271868736755140680553406587028848188838710827766966087117968495732209916382118738258217398528253251 := rfl
  have hBridge22 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0) = N3.frac (-17617389480550089150192115886088200668646594889316181859376394288657135597322320151789336617636735993498039146391129845173069575586803300) (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17617389480550089150192115886088200668646594889316181859376394288657135597322320151789336617636735993498039146391129845173069575586803300 : Int) * (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) = (-35234778961100178300384231772176401337293189778632363718752788577314271194644640303578673235273471986996078292782259690346139151173606600 : Int) * 1 * 318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) = N3.frac (-35234778961100178300384231772176401337293189778632363718752788577314271194644640303578673235273471986996078292782259690346139151173606600) (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13980016045944292318326783038576739040290669887413344180931190129328347867210748832356621247433073945383425582487848813825010089102527205173030064138179352075567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115083281425 : Int) * (5396930677929138074722719907837683379729585623836570820899735728883108204463816798295811530457628880984614706163835585117340087890625 : Int) * (13980016045944292318326783038576739040290669887413344180931190129328347867210748832356621247433073945383425582487848813825010089102527205173030064138179352075567 : Int) = (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 2083939974127 * 6708454283478473466014053679452551363650839908611344441986095989728403605407898171288602662832466693305870772858452412253591442814907629357435990721 := rfl
  have hBridge32 : ((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) = N3.frac (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625) (13980016045944292318326783038576739040290669887413344180931190129328347867210748832356621247433073945383425582487848813825010089102527205173030064138179352075567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2083939974127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115083281425 : Int) * (-115083281425 : Int) * (4342805815764441429412129 : Int) = (13244161663545750030625 : Int) * 2083939974127 * 2083939974127 := rfl
  have hBridge37 : (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) = N3.frac (13244161663545750030625) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082P02LogY ^ 2) = (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogY) := pow_two q11EdgeS003G011082P02LogY
  have hBridge39 : (q11EdgeS003G011082P02LogY ^ 2) = N3.frac (13244161663545750030625) (4342805815764441429412129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4342805815764441429412129 - (13244161663545750030625 : Int) * 1) * (4342805815764441429412129 : Int) = (4329561654100895679381504 : Int) * 1 * 4342805815764441429412129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2)) = N3.frac (4329561654100895679381504) (4342805815764441429412129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13980016045944292318326783038576739040290669887413344180931190129328347867210748832356621247433073945383425582487848813825010089102527205173030064138179352075567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4342805815764441429412129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13937381491136582543460483693297125446948401419981537276279179016926782173668294673688622894910619133064628675286071196498095219603866026049031710863890623496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4329561654100895679381504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 4342805815764441429412129 * (13937381491136582543460483693297125446948401419981537276279179016926782173668294673688622894910619133064628675286071196498095219603866026049031710863890623496192 : Int) = (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 13980016045944292318326783038576739040290669887413344180931190129328347867210748832356621247433073945383425582487848813825010089102527205173030064138179352075567 * (4329561654100895679381504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))) = N3.frac (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625) (13937381491136582543460483693297125446948401419981537276279179016926782173668294673688622894910619133064628675286071196498095219603866026049031710863890623496192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13937381491136582543460483693297125446948401419981537276279179016926782173668294673688622894910619133064628675286071196498095219603866026049031710863890623496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * (6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 : Int) = (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 1 * 13937381491136582543460483693297125446948401419981537276279179016926782173668294673688622894910619133064628675286071196498095219603866026049031710863890623496192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2)))) = N3.frac (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625) (6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G011082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G011082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((61526771647 : Int) * 1099511627776 - (984428346351 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (984428346351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (984428346351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (984428346351 : Int) = (1 : Int) * 1099511627776 * (984428346351 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) / q11EdgeS003G011082P02LogDown) = N3.frac (1) (984428346351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35234778961100178300384231772176401337293189778632363718752788577314271194644640303578673235273471986996078292782259690346139151173606600 : Int) * 6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 - (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877) * (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) = (-25425191313450074926691535554135648746501950489365680569124175177068672254752906317175776372953402611123167208633209714722585179912096197755781503569908808695025 : Int) * 318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 * 6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) = N3.frac (-25425191313450074926691535554135648746501950489365680569124175177068672254752906317175776372953402611123167208633209714722585179912096197755781503569908808695025) (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25425191313450074926691535554135648746501950489365680569124175177068672254752906317175776372953402611123167208633209714722585179912096197755781503569908808695025 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) * (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Int) = (139892806668543647810456230790444231777939235584332958808303258430647231979768434322649916569339728536765456557196737183089915485643096349029154318997222974591653468986105552731 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogK : Rat) * L2.lo)) = N3.frac (139892806668543647810456230790444231777939235584332958808303258430647231979768434322649916569339728536765456557196737183089915485643096349029154318997222974591653468986105552731) (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35234778961100178300384231772176401337293189778632363718752788577314271194644640303578673235273471986996078292782259690346139151173606600 : Int) * 6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 + (621096492039335033260997453995134179609465042746618267988547558595182242423035869827919338758415263548560245324646372799488390982151031494140625 : Int) * 318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877) * (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) = (-25425191313450033934323060958023453520669986810509826344431353900262985010614039035147776452585993968446809153225815509746393753251491431521976681601830195413775 : Int) * 318692948122264326181529326929043475645448043766711295014609268451153852592726060773905694992982643065885356851271450534109327767443636877 * 6968690745568291271730241846648562723474200709990768638139589508463391086834147336844311447455309566532314337643035598249047609801933013024515855431945311748096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) = N3.frac (-25425191313450033934323060958023453520669986810509826344431353900262985010614039035147776452585993968446809153225815509746393753251491431521976681601830195413775) (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (984428346351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25425191313450033934323060958023453520669986810509826344431353900262985010614039035147776452585993968446809153225815509746393753251491431521976681601830195413775 : Int) * 984428346351 + (1 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) * (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) = (-25425191313216429532889298843392260770858763968404760217200172816007146350310475878608015259880145066442241874042691237795631015576827957132691968827854374683407 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 * 984428346351 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) / q11EdgeS003G011082P02LogDown)) = N3.frac (-25425191313216429532889298843392260770858763968404760217200172816007146350310475878608015259880145066442241874042691237795631015576827957132691968827854374683407) (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25425191313216429532889298843392260770858763968404760217200172816007146350310475878608015259880145066442241874042691237795631015576827957132691968827854374683407 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168) * (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Int) = (139892806668655058616283452803894327526639083035943393098079726520666895139405715428705340746893053841232014007549677221922621417602109615643842561427424511185680056691006480549 : Int) * 229966794603753611967097980939402569874648623429695365058606453779291905865526862115862277766025215695566373142220174742218571123463789429809023229254195287687168 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) / q11EdgeS003G011082P02LogDown)) + ((q11EdgeS003G011082P02LogK : Rat) * L2.hi)) = N3.frac (139892806668655058616283452803894327526639083035943393098079726520666895139405715428705340746893053841232014007549677221922621417602109615643842561427424511185680056691006480549) (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1402684465171 : Int) * 109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 ≤ (139892806668543647810456230790444231777939235584332958808303258430647231979768434322649916569339728536765456557196737183089915485643096349029154318997222974591653468986105552731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42368487045005040554556296008337810581389335440246661116011743639361480833683360754898178193799605277332426173639402785861545400018287175358580447802690524230048610214012256256 rfl
  have hInt115 : (139892806668543647810456230790444231777939235584332958808303258430647231979768434322649916569339728536765456557196737183089915485643096349029154318997222974591653468986105552731 : Int) * 1099511627776 < ((1402684465171 : Int)+1) * 109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67288225774930573061956947161161858433850677410369491198463532248743866735556666728022600922842972702502308334026314692994813663828200551715576899520820259769951389785987743743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogK : Rat) * L2.lo))) = N3.frac (1402684465171) 1099511627776 := root129_rdn_cert (1402684465171 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1402684465173 : Int)-1) * 109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 < (139892806668655058616283452803894327526639083035943393098079726520666895139405715428705340746893053841232014007549677221922621417602109615643842561427424511185680056691006480549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55209250691994169158697995234864848729223321168041413639178008251262423918332461207780145632832412890079099470246835501990963626466745873483824664713784065868495688195872129023 rfl
  have hInt119 : (139892806668655058616283452803894327526639083035943393098079726520666895139405715428705340746893053841232014007549677221922621417602109615643842561427424511185680056691006480549 : Int) * 1099511627776 ≤ (1402684465173 : Int) * 109656712819935613616513243169499669015240012850616152314475275888105347569240027482920779116642577979834734507665717478856359063846487727074157347323510784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54447462127941444457815247934634820286016691682574738675297267636842923650907566275140633483810165089755635037418881976865395437379741853590332682609726718131504311804127870976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) / q11EdgeS003G011082P02LogDown)) + ((q11EdgeS003G011082P02LogK : Rat) * L2.hi))) = N3.frac (1402684465173) 1099511627776 := root129_rup_cert (1402684465173 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082P02LogPositive.lo = N3.frac (1402684465171) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082P02LogPositive.hi = N3.frac (1402684465173) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1402684465171 : Int) * 1099511627776 = (1402684465171 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogK : Rat) * L2.lo))) = q11EdgeS003G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1402684465173 : Int) * 1099511627776 = (1402684465173 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082P02LogY * q11EdgeS003G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P02LogY) * q11EdgeS003G011082P02LogP6) / ((1 : Rat) - (q11EdgeS003G011082P02LogY ^ 2))))) + ((q11EdgeS003G011082P02LogUp - q11EdgeS003G011082P02LogDown) / q11EdgeS003G011082P02LogDown)) + ((q11EdgeS003G011082P02LogK : Rat) * L2.hi))) = q11EdgeS003G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082P02LogValue : QI := ⟨((1402684465171 : Rat) / 1099511627776), ((1402684465173 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G011082P02LogValue_exact : logI q11EdgeS003G011082P02LogArgument = q11EdgeS003G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P02LogArgument q11EdgeS003G011082P02LogK q11EdgeS003G011082P02LogPositive q11EdgeS003G011082P02LogValue q11EdgeS003G011082P02LogK_exact q11EdgeS003G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02LogArgument = N3.frac (1399032994266253439330702812831923539321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (1399032994266253439330702812831923539321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1399032994266253439330702812831923539320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P02LogPositive.lo = N3.frac (1402684465171) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082P02LogPositive.hi = N3.frac (1402684465173) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G011082P02LogValue.lo = N3.frac (1402684465171) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082P02LogValue.hi = N3.frac (1402684465173) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1402684465171 : Int) * 1099511627776 = (1402684465171 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082P02LogPositive.lo = q11EdgeS003G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1402684465173 : Int) * 1099511627776 = (1402684465173 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G011082P02LogPositive.hi = q11EdgeS003G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P02AtanMagnitude : Rat := ((37082538051344159861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082P02AtanReduced : Rat := ((4890640646875000000 : Rat) / 37082538051344159861)
def q11EdgeS003G011082P02AtanRatio : Rat := ((-1030586791990832933 : Rat) / 9012987814838331732)
def q11EdgeS003G011082P02AtanDown : Rat := ((-62861627271 : Rat) / 549755813888)
def q11EdgeS003G011082P02AtanUp : Rat := ((-125723254541 : Rat) / 1099511627776)
def q11EdgeS003G011082P02AtanIndex : Nat := 1
theorem q11EdgeS003G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P02AtanArgument = q11EdgeS003G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P02AtanArgument = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (37082538051344159861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37082538051344159861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P02AtanMagnitude = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37082538051344159861 : Int) * 4890640646875000000 = (37082538051344159861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082P02AtanArgument = q11EdgeS003G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P02AtanMagnitude = q11EdgeS003G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P02AtanMagnitude = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (37082538051344159861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32191897404469159860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (37082538051344159861 : Int) = (4890640646875000000 : Int) * 1 * (37082538051344159861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P02AtanMagnitude) = N3.frac (4890640646875000000) (37082538051344159861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P02AtanReduced = N3.frac (4890640646875000000) (37082538051344159861) := rfl
  have hInt14 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 37082538051344159861 = (4890640646875000000 : Int) * 37082538051344159861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P02AtanMagnitude) = q11EdgeS003G011082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P02AtanIndex_exact : atIdx q11EdgeS003G011082P02AtanReduced = q11EdgeS003G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P02AtanReduced = N3.frac (4890640646875000000) (37082538051344159861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (37082538051344159861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082538051344159860 rfl
  have hInt12 : (1 : Int) * 37082538051344159861 ≤ (4890640646875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042587123655840139 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (37082538051344159861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37082538051344159860 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4890640646875000000 : Int) * 8 < (3 : Int) * 37082538051344159861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72122488979032479582 rfl
  have hBridge25 : q11EdgeS003G011082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P02AtanIndex]
theorem q11EdgeS003G011082P02AtanRatio_exact : (q11EdgeS003G011082P02AtanReduced - (q11EdgeS003G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P02AtanReduced * ((q11EdgeS003G011082P02AtanIndex : Rat) / 4)) = q11EdgeS003G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P02AtanReduced = N3.frac (4890640646875000000) (37082538051344159861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148330152205376639444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 4 - (1 : Int) * 37082538051344159861) * (148330152205376639444 : Int) = (-17519975463844159861 : Int) * 37082538051344159861 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P02AtanReduced - ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17519975463844159861) (148330152205376639444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (1 : Int) * (37082538051344159861 : Int) = (1222660161718750000 : Int) * 37082538051344159861 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P02AtanReduced * ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1222660161718750000) (37082538051344159861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 37082538051344159861 + (1222660161718750000 : Int) * 1) * (37082538051344159861 : Int) = (38305198213062909861 : Int) * 1 * 37082538051344159861 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P02AtanReduced * ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (38305198213062909861) (37082538051344159861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148330152205376639444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37082538051344159861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9012987814838331732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38305198213062909861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17519975463844159861 : Int) * 37082538051344159861 * (9012987814838331732 : Int) = (-1030586791990832933 : Int) * 148330152205376639444 * (38305198213062909861 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P02AtanReduced - ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P02AtanReduced * ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1030586791990832933) (9012987814838331732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P02AtanRatio = N3.frac (-1030586791990832933) (9012987814838331732) := rfl
  have hInt35 : (9012987814838331732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9012987814838331732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1030586791990832933 : Int) * 9012987814838331732 = (-1030586791990832933 : Int) * 9012987814838331732 := rfl
  have hBridge38 : ((q11EdgeS003G011082P02AtanReduced - ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P02AtanReduced * ((q11EdgeS003G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P02AtanDown_exact : rdn q11EdgeS003G011082P02AtanRatio = q11EdgeS003G011082P02AtanDown := by
  have hBridge1 : q11EdgeS003G011082P02AtanRatio = N3.frac (-1030586791990832933) (9012987814838331732) := rfl
  have hInt2 : 0 < (9012987814838331732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-125723254542 : Int) * 9012987814838331732 ≤ (-1030586791990832933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2577307087973379736 rfl
  have hInt4 : (-1030586791990832933 : Int) * 1099511627776 < ((-125723254542 : Int)+1) * 9012987814838331732 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6435680726864951995 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P02AtanRatio) = N3.frac (-125723254542) 1099511627776 := root129_rdn_cert (-125723254542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125723254542 : Int) * 549755813888 = (-62861627271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P02AtanRatio) = q11EdgeS003G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P02AtanUp_exact : rup q11EdgeS003G011082P02AtanRatio = q11EdgeS003G011082P02AtanUp := by
  have hBridge1 : q11EdgeS003G011082P02AtanRatio = N3.frac (-1030586791990832933) (9012987814838331732) := rfl
  have hInt2 : 0 < (9012987814838331732 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-125723254541 : Int)-1) * 9012987814838331732 < (-1030586791990832933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2577307087973379735 rfl
  have hInt4 : (-1030586791990832933 : Int) * 1099511627776 ≤ (-125723254541 : Int) * 9012987814838331732 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6435680726864951996 rfl
  have hBridge5 : (rup q11EdgeS003G011082P02AtanRatio) = N3.frac (-125723254541) 1099511627776 := root129_rup_cert (-125723254541 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P02AtanUp = N3.frac (-125723254541) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-125723254541 : Int) * 1099511627776 = (-125723254541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P02AtanRatio) = q11EdgeS003G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P02AtanH0 : Rat := ((966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G011082P02AtanH1 : Rat := ((3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G011082P02AtanH2 : Rat := ((2106085187736625210165492031544498085458257018604554918003517535461575213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G011082P02AtanH3 : Rat := ((994673840361507134795201024483296383222554378151 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G011082P02AtanH4 : Rat := ((3288981746291807052275015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P02AtanP1 : Rat := ((3951584183158130907441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G011082P02AtanP2 : Rat := ((15615017556585512674399590595294114109168481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G011082P02AtanP3 : Rat := ((61704056396339836267033464902756789577460052450105036238485567121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G011082P02AtanP4 : Rat := ((243828773292473794516363062901342726588337752534593106942503947665284359159425243847361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G011082P02AtanP5 : Rat := ((963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G011082P02AtanP6 : Rat := ((3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G011082P02AtanH6_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 6 0 = q11EdgeS003G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P02AtanH5_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 5 1 = q11EdgeS003G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3951584183158130907441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH6)) = q11EdgeS003G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 5 0 q11EdgeS003G011082P02AtanH6 q11EdgeS003G011082P02AtanH5 q11EdgeS003G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f51aff07a98fa46 : q11EdgeS003G011082P02AtanH4 = N3.frac (3288981746291807052275015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanH4_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 4 2 = q11EdgeS003G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH4 = N3.frac (3288981746291807052275015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f51aff07a98fa46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3951584183158130907441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3951584183158130907441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH5) = N3.frac (-3951584183158130907441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3951584183158130907441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288981746291807052275015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH5)) = N3.frac (3288981746291807052275015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288981746291807052275015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288981746291807052275015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH5)) = q11EdgeS003G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 4 1 q11EdgeS003G011082P02AtanH5 q11EdgeS003G011082P02AtanH4 q11EdgeS003G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9655d510cb54868b : q11EdgeS003G011082P02AtanH3 = N3.frac (994673840361507134795201024483296383222554378151) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanH3_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 3 3 = q11EdgeS003G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH3 = N3.frac (994673840361507134795201024483296383222554378151) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9655d510cb54868b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH4 = N3.frac (3288981746291807052275015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f51aff07a98fa46
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3951584183158130907441 : Int) * (3288981746291807052275015 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1444076471926945924261756858449741827271320735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH4) = N3.frac (-1444076471926945924261756858449741827271320735) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1444076471926945924261756858449741827271320735 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994673840361507134795201024483296383222554378151 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH4)) = N3.frac (994673840361507134795201024483296383222554378151) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994673840361507134795201024483296383222554378151 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994673840361507134795201024483296383222554378151 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH4)) = q11EdgeS003G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 3 2 q11EdgeS003G011082P02AtanH4 q11EdgeS003G011082P02AtanH3 q11EdgeS003G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5fe312875723dbdd : q11EdgeS003G011082P02AtanH2 = N3.frac (2106085187736625210165492031544498085458257018604554918003517535461575213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanH2_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 2 4 = q11EdgeS003G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH2 = N3.frac (2106085187736625210165492031544498085458257018604554918003517535461575213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fe312875723dbdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH3 = N3.frac (994673840361507134795201024483296383222554378151) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9655d510cb54868b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3951584183158130907441 : Int) * (994673840361507134795201024483296383222554378151 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3930537414973687272882554807365150779336908964784828197307985093721591 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH3) = N3.frac (-3930537414973687272882554807365150779336908964784828197307985093721591) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3930537414973687272882554807365150779336908964784828197307985093721591 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106085187736625210165492031544498085458257018604554918003517535461575213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH3)) = N3.frac (2106085187736625210165492031544498085458257018604554918003517535461575213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106085187736625210165492031544498085458257018604554918003517535461575213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106085187736625210165492031544498085458257018604554918003517535461575213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH3)) = q11EdgeS003G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 2 3 q11EdgeS003G011082P02AtanH3 q11EdgeS003G011082P02AtanH2 q11EdgeS003G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_71a17b3c4083c76e : q11EdgeS003G011082P02AtanH1 = N3.frac (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanH1_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 1 5 = q11EdgeS003G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH1 = N3.frac (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71a17b3c4083c76e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH2 = N3.frac (2106085187736625210165492031544498085458257018604554918003517535461575213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fe312875723dbdd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3951584183158130907441 : Int) * (2106085187736625210165492031544498085458257018604554918003517535461575213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8322372916243670912173850513658162287903016820490897294415707320212917791868150764218962859933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH2) = N3.frac (-8322372916243670912173850513658162287903016820490897294415707320212917791868150764218962859933) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8322372916243670912173850513658162287903016820490897294415707320212917791868150764218962859933 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH2)) = N3.frac (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH2)) = q11EdgeS003G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 1 4 q11EdgeS003G011082P02AtanH2 q11EdgeS003G011082P02AtanH1 q11EdgeS003G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bd277c27a50dd4a : q11EdgeS003G011082P02AtanH0 = N3.frac (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanH0_exact : hsum (-q11EdgeS003G011082P02AtanDown ^ 2) 0 6 = q11EdgeS003G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge8 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (-3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P02AtanH0 = N3.frac (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bd277c27a50dd4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P02AtanH1 = N3.frac (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_71a17b3c4083c76e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3951584183158130907441 : Int) * (3187357134491700165865366561253078497988014547613962137919920921053246381099186999890313437477161 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4198370012911208598742592346151982093357294207622294402440442988825164530596882624882649688589038154226214162214151667 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH1) = N3.frac (-4198370012911208598742592346151982093357294207622294402440442988825164530596882624882649688589038154226214162214151667) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4198370012911208598742592346151982093357294207622294402440442988825164530596882624882649688589038154226214162214151667 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH1)) = N3.frac (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P02AtanDown ^ 2)) * q11EdgeS003G011082P02AtanH1)) = q11EdgeS003G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P02AtanDown ^ 2) 0 5 q11EdgeS003G011082P02AtanH1 q11EdgeS003G011082P02AtanH0 q11EdgeS003G011082P02AtanH1_exact hBridge33
theorem q11EdgeS003G011082P02AtanP0_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_083d61ec7105e388 : q11EdgeS003G011082P02AtanP1 = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP1_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP1 = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_083d61ec7105e388
  have hBridge2 : q11EdgeS003G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP0 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3951584183158130907441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3951584183158130907441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP0 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 0 q11EdgeS003G011082P02AtanP0 q11EdgeS003G011082P02AtanP1 q11EdgeS003G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7462cd5fbed1252e : q11EdgeS003G011082P02AtanP2 = N3.frac (15615017556585512674399590595294114109168481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP2_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP2 = N3.frac (15615017556585512674399590595294114109168481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7462cd5fbed1252e
  have hBridge2 : q11EdgeS003G011082P02AtanP1 = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_083d61ec7105e388
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3951584183158130907441 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15615017556585512674399590595294114109168481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP1 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (15615017556585512674399590595294114109168481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15615017556585512674399590595294114109168481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15615017556585512674399590595294114109168481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP1 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 1 q11EdgeS003G011082P02AtanP1 q11EdgeS003G011082P02AtanP2 q11EdgeS003G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a7a66269c6e7c36 : q11EdgeS003G011082P02AtanP3 = N3.frac (61704056396339836267033464902756789577460052450105036238485567121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP3_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP3 = N3.frac (61704056396339836267033464902756789577460052450105036238485567121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a7a66269c6e7c36
  have hBridge2 : q11EdgeS003G011082P02AtanP2 = N3.frac (15615017556585512674399590595294114109168481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7462cd5fbed1252e
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15615017556585512674399590595294114109168481 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (61704056396339836267033464902756789577460052450105036238485567121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP2 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (61704056396339836267033464902756789577460052450105036238485567121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61704056396339836267033464902756789577460052450105036238485567121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (61704056396339836267033464902756789577460052450105036238485567121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP2 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 2 q11EdgeS003G011082P02AtanP2 q11EdgeS003G011082P02AtanP3 q11EdgeS003G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3e1e88c9ecee49f : q11EdgeS003G011082P02AtanP4 = N3.frac (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP4_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP4 = N3.frac (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3e1e88c9ecee49f
  have hBridge2 : q11EdgeS003G011082P02AtanP3 = N3.frac (61704056396339836267033464902756789577460052450105036238485567121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3a7a66269c6e7c36
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61704056396339836267033464902756789577460052450105036238485567121 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP3 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP3 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 3 q11EdgeS003G011082P02AtanP3 q11EdgeS003G011082P02AtanP4 q11EdgeS003G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e16bff37d6ab846 : q11EdgeS003G011082P02AtanP5 = N3.frac (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP5_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP5 = N3.frac (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e16bff37d6ab846
  have hBridge2 : q11EdgeS003G011082P02AtanP4 = N3.frac (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3e1e88c9ecee49f
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243828773292473794516363062901342726588337752534593106942503947665284359159425243847361 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP4 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP4 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 4 q11EdgeS003G011082P02AtanP4 q11EdgeS003G011082P02AtanP5 q11EdgeS003G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01fdc8bc0a9b98b1 : q11EdgeS003G011082P02AtanP6 = N3.frac (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanP6_exact : (q11EdgeS003G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P02AtanP6 = N3.frac (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01fdc8bc0a9b98b1
  have hBridge2 : q11EdgeS003G011082P02AtanP5 = N3.frac (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6e16bff37d6ab846
  have hBridge3 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62861627271 : Int) * (-62861627271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3951584183158130907441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P02AtanDown ^ 2) = (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanDown) := pow_two q11EdgeS003G011082P02AtanDown
  have hBridge10 : (q11EdgeS003G011082P02AtanDown ^ 2) = N3.frac (3951584183158130907441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963509923941389144533817160468965068708172502790225288590919795753719158108712158005333867688648897023113201 : Int) * (3951584183158130907441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P02AtanP5 * (q11EdgeS003G011082P02AtanDown ^ 2)) = N3.frac (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P02AtanP5 * (q11EdgeS003G011082P02AtanDown ^ 2)) = q11EdgeS003G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P02AtanDown ^ 2) 5 q11EdgeS003G011082P02AtanP5 q11EdgeS003G011082P02AtanP6 q11EdgeS003G011082P02AtanP5_exact hBridge19
def q11EdgeS003G011082P02AtanSeries : QI := ⟨((-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111 : Rat) / (5005 * 2 ^ 507)), ((-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G011082P02AtanShifted : QI := ⟨((26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033 : Rat) / (477313995361328125 * 2 ^ 507)), ((26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G011082P02AtanPositive : QI := ⟨((287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Rat) / (477313995361328125 * 2 ^ 507)), ((287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G011082P02AtanValue : QI := ⟨((395732879913 : Rat) / 274877906944), ((791465759827 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e73988c11c998fa6 : q11EdgeS003G011082P02AtanSeries.lo = N3.frac (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b80bbe66b033cd0 : q11EdgeS003G011082P02AtanSeries.hi = N3.frac (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanSeries_exact : atser q11EdgeS003G011082P02AtanRatio = q11EdgeS003G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P02AtanRatio q11EdgeS003G011082P02AtanDown q11EdgeS003G011082P02AtanUp q11EdgeS003G011082P02AtanH0 q11EdgeS003G011082P02AtanP6 q11EdgeS003G011082P02AtanSeries
    q11EdgeS003G011082P02AtanDown_exact q11EdgeS003G011082P02AtanUp_exact q11EdgeS003G011082P02AtanH0_exact q11EdgeS003G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02AtanDown = N3.frac (-62861627271) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082P02AtanUp = N3.frac (-125723254541) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P02AtanH0 = N3.frac (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1bd277c27a50dd4a
  have hBridge7 : q11EdgeS003G011082P02AtanP6 = N3.frac (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_01fdc8bc0a9b98b1
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62861627271 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62861627270 rfl
  have hBridge11 : q11EdgeS003G011082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-62861627271 : Int) * (966667062666248759191812955721386662063807481416646311495805506491789419919094386840364870831775283235249099518945794573 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-60766264588478128972081981217306635273925901515914479488086288228996237336775414321427303887869117597964683902798355941300860600283 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) = N3.frac (-60766264588478128972081981217306635273925901515914479488086288228996237336775414321427303887869117597964683902798355941300860600283) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P02AtanDown) = N3.frac (62861627271) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62861627271) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62861627271 : Int) * (3807390575762687061188993556646374440383258064294331848881471451671695440141849147096071348065932567132706189831608437024996228641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) = N3.frac (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat)) = N3.frac (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-60766264588478128972081981217306635273925901515914479488086288228996237336775414321427303887869117597964683902798355941300860600283 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) - (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat))) = N3.frac (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-60766264588478128972081981217306635273925901515914479488086288228996237336775414321427303887869117597964683902798355941300860600283 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (239338767248712120589876883045525014824873578826275242322371356653013408618827212453462489110543159768116361698749139822684189035011236868711 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238751195223180206601363896952897162961502627296019728967383714323151963617248563074250316261037987840567191988269505603292787634257012943943543896204751641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) + (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat))) = N3.frac (-238751195223180206601363896952897162961502627296019728967383714323151963617248563074250316261037987840567191988269505603292787634257012943943543896204751641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-125723254541 : Int) * 549755813888 - (-62861627271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G011082P02AtanUp - q11EdgeS003G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-238751195223180206601363896952897162961502627296019728967383714323151963617248563074250316261037987840567191988269505603292787634257012943943543896204751641 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) + (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P02AtanUp - q11EdgeS003G011082P02AtanDown)) = N3.frac (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P02AtanSeries.lo = N3.frac (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e73988c11c998fa6
  have hBridge53 : q11EdgeS003G011082P02AtanSeries.hi = N3.frac (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b80bbe66b033cd0
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) - (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat))) = q11EdgeS003G011082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P02AtanDown * q11EdgeS003G011082P02AtanH0) + (((-q11EdgeS003G011082P02AtanDown) * q11EdgeS003G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P02AtanUp - q11EdgeS003G011082P02AtanDown)) = q11EdgeS003G011082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_382d0025458e7186 : q11EdgeS003G011082P02AtanShifted.lo = N3.frac (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d941e1a96d0380 : q11EdgeS003G011082P02AtanShifted.hi = N3.frac (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanShifted_exact : atanS q11EdgeS003G011082P02AtanReduced = q11EdgeS003G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P02AtanReduced q11EdgeS003G011082P02AtanRatio q11EdgeS003G011082P02AtanIndex q11EdgeS003G011082P02AtanSeries q11EdgeS003G011082P02AtanShifted
    q11EdgeS003G011082P02AtanIndex_exact q11EdgeS003G011082P02AtanRatio_exact q11EdgeS003G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P02AtanSeries.lo = N3.frac (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e73988c11c998fa6
  have hBridge9 : q11EdgeS003G011082P02AtanSeries.hi = N3.frac (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b80bbe66b033cd0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-238751195223364497452145405285751368161447681557434881623079946259740189561871383398886813214627153957182310221290955201800824471920479769500502548593659111 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P02AtanSeries.lo) = N3.frac (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-238751195221272937131841003750008381939149746758877183349214991104151709639840727923762898423061653362316120538604596693348617694365445912904134976776287001 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P02AtanSeries.hi) = N3.frac (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P02AtanShifted.lo = N3.frac (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_382d0025458e7186
  have hBridge21 : q11EdgeS003G011082P02AtanShifted.hi = N3.frac (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d941e1a96d0380
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P02AtanSeries.lo) = q11EdgeS003G011082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P02AtanSeries.hi) = q11EdgeS003G011082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6804ac32429ed73b : q11EdgeS003G011082P02AtanPositive.lo = N3.frac (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0c43647937ac434 : q11EdgeS003G011082P02AtanPositive.hi = N3.frac (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P02AtanPositive_exact : atanP q11EdgeS003G011082P02AtanMagnitude = q11EdgeS003G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P02AtanMagnitude q11EdgeS003G011082P02AtanReduced q11EdgeS003G011082P02AtanShifted q11EdgeS003G011082P02AtanPositive
    q11EdgeS003G011082P02AtanReduced_exact q11EdgeS003G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02AtanMagnitude = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (37082538051344159861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32191897404469159860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P02AtanShifted.lo = N3.frac (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_382d0025458e7186
  have hBridge24 : q11EdgeS003G011082P02AtanShifted.hi = N3.frac (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d941e1a96d0380
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26224610799328947428371287270520860637744851338860285776828046023569696494264098358591583087937598964521177543678572313913103887473682680637856880044025389258347682976311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P02AtanShifted.hi) = N3.frac (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (26224610799129480692102430129614702678998090541997782294427428969932903550738802429709162633700339861838393845922597259465310416309552085966697378178210784841369917337033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P02AtanShifted.lo) = N3.frac (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P02AtanPositive.lo = N3.frac (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6804ac32429ed73b
  have hBridge46 : q11EdgeS003G011082P02AtanPositive.hi = N3.frac (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0c43647937ac434
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P02AtanShifted.hi) = q11EdgeS003G011082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P02AtanShifted.lo) = q11EdgeS003G011082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P02AtanValue_exact : atanI q11EdgeS003G011082P02AtanArgument = q11EdgeS003G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P02AtanArgument q11EdgeS003G011082P02AtanMagnitude q11EdgeS003G011082P02AtanPositive q11EdgeS003G011082P02AtanValue
    q11EdgeS003G011082P02AtanMagnitude_exact q11EdgeS003G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02AtanArgument = N3.frac (37082538051344159861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (37082538051344159861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37082538051344159861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P02AtanPositive.lo = N3.frac (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6804ac32429ed73b
  have hBridge10 : q11EdgeS003G011082P02AtanPositive.hi = N3.frac (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0c43647937ac434
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1582931519652 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 154459937932294637031095006648599045928971955670453858863600499666590732851231412410304381160948271810342186127865069127155005335285840572454290414448772440225656428560384 rfl
  have hInt13 : (287921615579529789143527701280170850203854443554964672961884279370752910306201147580652746714849501614453931315884322304281194282281798214098251138329115671715568871550409 : Int) * 1099511627776 < ((1582931519652 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45531761195149089280135638280870360282506235741234852945040531794849082224518052277082909025711277830040966387496724762018973778632084137407883420815227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P02AtanPositive.lo) = N3.frac (1582931519652) 1099511627776 := root129_rdn_cert (1582931519652 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1582931519654 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173784235786454115739313946554459292423963779529408929516926572593536751996254590125131756781658506308886125683610680761579148255322828798437859082951371359772639003410431 rfl
  have hInt17 : (287921615579729255880796516916714226794157357576474523475342287381448146808769648666842366244465508040573651464573595106930903516022737778215280535764519899681857506366007 : Int) * 1099511627776 ≤ (1582931519654 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26207463340989610571916698375010113787514411882279782291714458867903063079494874562255533405001043331497026831751113127594830858595095911424314752312628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G011082P02AtanPositive.hi) = N3.frac (1582931519654) 1099511627776 := root129_rup_cert (1582931519654 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P02AtanValue.lo = N3.frac (395732879913) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G011082P02AtanValue.hi = N3.frac (791465759827) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1582931519652 : Int) * 274877906944 = (395732879913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P02AtanPositive.lo) = q11EdgeS003G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1582931519654 : Int) * 549755813888 = (791465759827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P02AtanPositive.hi) = q11EdgeS003G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P02 : EV := ⟨⟨((-177679307425 : Rat) / 549755813888), ((-177679307423 : Rat) / 549755813888)⟩, ⟨((1402684465171 : Rat) / 2199023255552), ((1402684465173 : Rat) / 2199023255552)⟩, ⟨((395732879913 : Rat) / 274877906944), ((791465759827 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G011082P02AtU_exact : edge q11EdgeS003G011082P02U q11EdgeS003G011082Y = q11EdgeS003G011082P02 := by
  refine q11Edge082_exact q11EdgeS003G011082P02U q11EdgeS003G011082Y q11EdgeS003G011082P02LogArgument q11EdgeS003G011082P02AtanArgument q11EdgeS003G011082P02LogValue q11EdgeS003G011082P02AtanValue q11EdgeS003G011082P02
    q11EdgeS003G011082P02LogArgument_exact q11EdgeS003G011082P02AtanArgument_exact q11EdgeS003G011082P02LogValue_exact q11EdgeS003G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P02U = N3.frac (37082538051344159861) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (37082538051344159861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37082538051344159861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P02LogValue.lo = N3.frac (1402684465171) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082P02LogValue.hi = N3.frac (1402684465173) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1402684465171 : Int) * (2199023255552 : Int) = (1402684465171 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) = N3.frac (1402684465171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1402684465173 : Int) * (2199023255552 : Int) = (1402684465173 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) = N3.frac (1402684465173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P02AtanValue.lo = N3.frac (395732879913) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G011082P02AtanValue.hi = N3.frac (791465759827) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1402684465171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-796338790381 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-796338790381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1498730912490493506129756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37082538051344159861 : Int) * (-796338790381 : Int) * (1498730912490493506129756160000 : Int) = (-1018284948140165970166808037829 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1018284948140165970166808037829) (1498730912490493506129756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135822488944450973993009152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (395732879913 : Int) * (135822488944450973993009152 : Int) = (48384682695185525343046875 : Int) * 3952954690450889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.lo) = N3.frac (48384682695185525343046875) (135822488944450973993009152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1498730912490493506129756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135822488944450973993009152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1018284948140165970166808037829 : Int) * 135822488944450973993009152 + (48384682695185525343046875 : Int) * 1498730912490493506129756160000) * (43463196462224311677762928640000 : Int) = (-14047165033605445025062433097041 : Int) * 1498730912490493506129756160000 * 135822488944450973993009152 := rfl
  have hBridge57 : ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.lo)) = N3.frac (-14047165033605445025062433097041) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1402684465173 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-796338790379 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-796338790379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (430328677843805066116464640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37082538051344159861 : Int) * (-796338790379 : Int) * (430328677843805066116464640000 : Int) = (-292378846494956911472621235419 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-292378846494956911472621235419) (430328677843805066116464640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (791465759827 : Int) * (271644977888901947986018304 : Int) = (96769365390493316702265625 : Int) * 3952954690450889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.hi) = N3.frac (96769365390493316702265625) (271644977888901947986018304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (430328677843805066116464640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-292378846494956911472621235419 : Int) * 271644977888901947986018304 + (96769365390493316702265625 : Int) * 430328677843805066116464640000) * (43463196462224311677762928640000 : Int) = (-14047165033511717386372244777319 : Int) * 430328677843805066116464640000 * 271644977888901947986018304 := rfl
  have hBridge77 : ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.hi)) = N3.frac (-14047165033511717386372244777319) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-355358614850 : Int) * 43463196462224311677762928640000 ≤ (-14047165033605445025062433097041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31819146161236937635147424989184 rfl
  have hInt80 : (-14047165033605445025062433097041 : Int) * 1099511627776 < ((-355358614850 : Int)+1) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11644050300987374042615503650815 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.lo))) = N3.frac (-355358614850) 1099511627776 := root129_rdn_cert (-355358614850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-355358614846 : Int)-1) * 43463196462224311677762928640000 < (-14047165033511717386372244777319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4484185358413758579377182867455 rfl
  have hInt84 : (-14047165033511717386372244777319 : Int) * 1099511627776 ≤ (-355358614846 : Int) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38979011103810553098385745772544 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.hi))) = N3.frac (-355358614846) 1099511627776 := root129_rup_cert (-355358614846 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P02.g.lo = N3.frac (-177679307425) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-355358614850 : Int) * 549755813888 = (-177679307425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.lo))) = q11EdgeS003G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P02.g.hi = N3.frac (-177679307423) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-355358614846 : Int) * 549755813888 = (-177679307423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P02AtanValue.hi))) = q11EdgeS003G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P02.l.lo = N3.frac (1402684465171) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1402684465171 : Int) * 2199023255552 = (1402684465171 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.lo) = q11EdgeS003G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P02.l.hi = N3.frac (1402684465173) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1402684465173 : Int) * 2199023255552 = (1402684465173 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P02LogValue.hi) = q11EdgeS003G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P02.a.lo = N3.frac (395732879913) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395732879913 : Int) * 274877906944 = (395732879913 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G011082P02AtanValue.lo = q11EdgeS003G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P02.a.hi = N3.frac (791465759827) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791465759827 : Int) * 549755813888 = (791465759827 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G011082P02AtanValue.hi = q11EdgeS003G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P02_exact : edge (q11EdgeS003G011082X - pinnedEdge 2) q11EdgeS003G011082Y = q11EdgeS003G011082P02 := by
  rw [q11EdgeS003G011082P02U_exact]
  exact q11EdgeS003G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
