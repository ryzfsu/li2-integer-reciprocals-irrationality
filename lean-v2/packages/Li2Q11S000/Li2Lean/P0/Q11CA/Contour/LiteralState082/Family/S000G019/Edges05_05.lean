/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G019.Coordinates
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
def q11EdgeS000G019082P05U : Rat := ((239245412107247650213 : Rat) / 156284956976933622500)
def q11EdgeS000G019082P05LogArgument : Rat := ((57267010633544512057773266488209998945369 : Rat) / 24424987777281993369065522770972506250000)
def q11EdgeS000G019082P05AtanArgument : Rat := ((239245412107247650213 : Rat) / 5351954706250000000)
theorem q11EdgeS000G019082P05U_exact : q11EdgeS000G019082X - pinnedEdge 5 = q11EdgeS000G019082P05U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (28 : Int) * 312569913953867245000) * (156284956976933622500 : Int) = (239245412107247650213 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 5) = N3.frac (239245412107247650213) (156284956976933622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P05U = N3.frac (239245412107247650213) (156284956976933622500) := rfl
  have hInt9 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239245412107247650213 : Int) * 156284956976933622500 = (239245412107247650213 : Int) * 156284956976933622500 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 5) = q11EdgeS000G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P05LogArgument_exact : q11EdgeS000G019082P05U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P05LogArgument := by
  have hBridge1 : q11EdgeS000G019082P05U = N3.frac (239245412107247650213) (156284956976933622500) := rfl
  have hInt2 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239245412107247650213 : Int) * (239245412107247650213 : Int) * (24424987777281993369065522770972506250000 : Int) = (57238367214366760533984203988209998945369 : Int) * 156284956976933622500 * 156284956976933622500 := rfl
  have hBridge6 : (q11EdgeS000G019082P05U * q11EdgeS000G019082P05U) = N3.frac (57238367214366760533984203988209998945369) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05U ^ 2) = (q11EdgeS000G019082P05U * q11EdgeS000G019082P05U) := pow_two q11EdgeS000G019082P05U
  have hBridge8 : (q11EdgeS000G019082P05U ^ 2) = N3.frac (57238367214366760533984203988209998945369) (24424987777281993369065522770972506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57238367214366760533984203988209998945369 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 24424987777281993369065522770972506250000) * (24424987777281993369065522770972506250000 : Int) = (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P05U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P05LogArgument = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := rfl
  have hInt23 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 = (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P05U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P05AtanArgument_exact : q11EdgeS000G019082P05U / q11EdgeS000G019082Y = q11EdgeS000G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P05U = N3.frac (239245412107247650213) (156284956976933622500) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239245412107247650213 : Int) * 62513982790773449 * (5351954706250000000 : Int) = (239245412107247650213 : Int) * 156284956976933622500 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P05U / q11EdgeS000G019082Y) = N3.frac (239245412107247650213) (5351954706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P05AtanArgument = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hInt10 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239245412107247650213 : Int) * 5351954706250000000 = (239245412107247650213 : Int) * 5351954706250000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P05U / q11EdgeS000G019082Y) = q11EdgeS000G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P05LogK : Int := 1
def q11EdgeS000G019082P05LogDown : Rat := ((20140025457 : Rat) / 17179869184)
def q11EdgeS000G019082P05LogUp : Rat := ((1288961629249 : Rat) / 1099511627776)
def q11EdgeS000G019082P05LogY : Rat := ((2960156273 : Rat) / 37319894641)
theorem q11EdgeS000G019082P05LogK_exact : logRed q11EdgeS000G019082P05LogArgument = q11EdgeS000G019082P05LogK := by
  have hBridge1 : q11EdgeS000G019082P05LogArgument = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := rfl
  have hInt2 : (24424987777281993369065522770972506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6282163493842727686372389925997109404729 : Int) * 57267010633544512057773266488209998945369 + (-14729207927717977144161407319976301388621 : Int) * 24424987777281993369065522770972506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P05LogArgument.num = (57267010633544512057773266488209998945369 : Int) ∧ q11EdgeS000G019082P05LogArgument.den = (24424987777281993369065522770972506250000 : Nat) := N3.canonical hInt2 (6282163493842727686372389925997109404729) (-14729207927717977144161407319976301388621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57267010633544512057773266488209998945369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57267010633544512057773266488209998945369 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57267010633544512057773266488209998945369 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24424987777281993369065522770972506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24424987777281993369065522770972506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24424987777281993369065522770972506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48849975554563986738131045541945012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57267010633544512057773266488209998945369 : Int) * 1 * (48849975554563986738131045541945012500000 : Int) = (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P05LogArgument / pow2z (1 : Int)) = N3.frac (57267010633544512057773266488209998945369) (48849975554563986738131045541945012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48849975554563986738131045541945012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849975554563986738131045541945012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57267010633544512057773266488209998945369 : Int) * 3 ≤ (4 : Int) * 48849975554563986738131045541945012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23598870317622410779204382703150053163893 rfl
  have hBridge42 : (q11EdgeS000G019082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48849975554563986738131045541945012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48849975554563986738131045541945012499999 rfl
  have hInt45 : (2 : Int) * 48849975554563986738131045541945012500000 ≤ (57267010633544512057773266488209998945369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74101080791505562697057708380739971836107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57267010633544512057773266488209998945369 : Int) - (Nat.log2 24424987777281993369065522770972506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G019082P05LogDown_exact : rdn (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK) = q11EdgeS000G019082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogArgument = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := rfl
  have hInt10 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48849975554563986738131045541945012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57267010633544512057773266488209998945369 : Int) * 1 * (48849975554563986738131045541945012500000 : Int) = (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK) = N3.frac (57267010633544512057773266488209998945369) (48849975554563986738131045541945012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48849975554563986738131045541945012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288961629248 : Int) * 48849975554563986738131045541945012500000 ≤ (57267010633544512057773266488209998945369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18258812946286002113276618114186886969344 rfl
  have hInt18 : (57267010633544512057773266488209998945369 : Int) * 1099511627776 < ((1288961629248 : Int)+1) * 48849975554563986738131045541945012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30591162608277984624854427427758125530655 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK)) = N3.frac (1288961629248) 1099511627776 := root129_rdn_cert (1288961629248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P05LogDown = N3.frac (20140025457) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288961629248 : Int) * 17179869184 = (20140025457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK)) = q11EdgeS000G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P05LogUp_exact : rup (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK) = q11EdgeS000G019082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogArgument = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := rfl
  have hInt10 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48849975554563986738131045541945012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57267010633544512057773266488209998945369 : Int) * 1 * (48849975554563986738131045541945012500000 : Int) = (57267010633544512057773266488209998945369 : Int) * 24424987777281993369065522770972506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK) = N3.frac (57267010633544512057773266488209998945369) (48849975554563986738131045541945012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48849975554563986738131045541945012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288961629249 : Int)-1) * 48849975554563986738131045541945012500000 < (57267010633544512057773266488209998945369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18258812946286002113276618114186886969343 rfl
  have hInt18 : (57267010633544512057773266488209998945369 : Int) * 1099511627776 ≤ (1288961629249 : Int) * 48849975554563986738131045541945012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30591162608277984624854427427758125530656 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK)) = N3.frac (1288961629249) 1099511627776 := root129_rup_cert (1288961629249 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P05LogUp = N3.frac (1288961629249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288961629249 : Int) * 1099511627776 = (1288961629249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P05LogArgument / pow2z q11EdgeS000G019082P05LogK)) = q11EdgeS000G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P05LogY_exact : logCoordinate q11EdgeS000G019082P05LogDown = q11EdgeS000G019082P05LogY := by
  have hBridge1 : q11EdgeS000G019082P05LogDown = N3.frac (20140025457) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((20140025457 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (2960156273 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P05LogDown - (1 : Rat)) = N3.frac (2960156273) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((20140025457 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (37319894641 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P05LogDown + (1 : Rat)) = N3.frac (37319894641) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2960156273 : Int) * 17179869184 * (37319894641 : Int) = (2960156273 : Int) * 17179869184 * (37319894641 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P05LogDown - (1 : Rat)) / (q11EdgeS000G019082P05LogDown + (1 : Rat))) = N3.frac (2960156273) (37319894641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P05LogDown = ((q11EdgeS000G019082P05LogDown - (1 : Rat)) / (q11EdgeS000G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P05LogDown = N3.frac (2960156273) (37319894641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt23 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2960156273 : Int) * 37319894641 = (2960156273 : Int) * 37319894641 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P05LogDown = q11EdgeS000G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P05LogH0 : Rat := ((18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868 : Rat) / 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465)
def q11EdgeS000G019082P05LogH1 : Rat := ((4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307 : Rat) / 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265)
def q11EdgeS000G019082P05LogH2 : Rat := ((1880756343442261258023149662180971681322826168509523058500876469088 : Rat) / 9361505417879379508686097658801012091324420511096140857971321729065)
def q11EdgeS000G019082P05LogH3 : Rat := ((192986832252918467950964829282554066698683695 : Rat) / 1344295889363713715444309928446416054022067573)
def q11EdgeS000G019082P05LogH4 : Rat := ((15399382622613976962452 : Rat) / 137884679065518711369219)
def q11EdgeS000G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P05LogP1 : Rat := ((8762525160581250529 : Rat) / 1392774536015340518881)
def q11EdgeS000G019082P05LogP2 : Rat := ((76781847189819470369589471457462779841 : Rat) / 1939820908172747064133203359951538317492161)
def q11EdgeS000G019082P05LogP3 : Rat := ((672802867876697894268081973083943183917783941340391785889 : Rat) / 2701733165333154259361067145397117486673714433216779468389991841)
def q11EdgeS000G019082P05LogP4 : Rat := ((5895452057880788099109135831907003655760494894497303356521503161855235985281 : Rat) / 3762905155784141197632251097466328864779742056167296393650361772393410588508296449921)
def q11EdgeS000G019082P05LogP5 : Rat := ((51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649 : Rat) / 5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401)
def q11EdgeS000G019082P05LogP6 : Rat := ((452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321 : Rat) / 7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281)
theorem q11EdgeS000G019082P05LogH6_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 6 0 = q11EdgeS000G019082P05LogH6 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P05LogH5_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 5 1 = q11EdgeS000G019082P05LogH5 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1392774536015340518881 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH6)) = q11EdgeS000G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 5 0 q11EdgeS000G019082P05LogH6 q11EdgeS000G019082P05LogH5 q11EdgeS000G019082P05LogH6_exact hBridge32
theorem q11EdgeS000G019082P05LogH4_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 4 2 = q11EdgeS000G019082P05LogH4 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH4 = N3.frac (15399382622613976962452) (137884679065518711369219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15320519896168745707691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (1 : Int) * (15320519896168745707691 : Int) = (8762525160581250529 : Int) * 1392774536015340518881 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH5) = N3.frac (8762525160581250529) (15320519896168745707691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15320519896168745707691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137884679065518711369219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15320519896168745707691 + (8762525160581250529 : Int) * 9) * (137884679065518711369219 : Int) = (15399382622613976962452 : Int) * 9 * 15320519896168745707691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH5)) = N3.frac (15399382622613976962452) (137884679065518711369219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137884679065518711369219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137884679065518711369219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15399382622613976962452 : Int) * 137884679065518711369219 = (15399382622613976962452 : Int) * 137884679065518711369219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH5)) = q11EdgeS000G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 4 1 q11EdgeS000G019082P05LogH5 q11EdgeS000G019082P05LogH4 q11EdgeS000G019082P05LogH5_exact hBridge32
theorem q11EdgeS000G019082P05LogH3_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 3 3 = q11EdgeS000G019082P05LogH3 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH3 = N3.frac (192986832252918467950964829282554066698683695) (1344295889363713715444309928446416054022067573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH4 = N3.frac (15399382622613976962452) (137884679065518711369219) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137884679065518711369219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192042269909101959349187132635202293431723939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (15399382622613976962452 : Int) * (192042269909101959349187132635202293431723939 : Int) = (134937477688072657396813806764539038137108 : Int) * 1392774536015340518881 * 137884679065518711369219 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH4) = N3.frac (134937477688072657396813806764539038137108) (192042269909101959349187132635202293431723939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192042269909101959349187132635202293431723939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1344295889363713715444309928446416054022067573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192042269909101959349187132635202293431723939 + (134937477688072657396813806764539038137108 : Int) * 7) * (1344295889363713715444309928446416054022067573 : Int) = (192986832252918467950964829282554066698683695 : Int) * 7 * 192042269909101959349187132635202293431723939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH4)) = N3.frac (192986832252918467950964829282554066698683695) (1344295889363713715444309928446416054022067573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1344295889363713715444309928446416054022067573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1344295889363713715444309928446416054022067573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192986832252918467950964829282554066698683695 : Int) * 1344295889363713715444309928446416054022067573 = (192986832252918467950964829282554066698683695 : Int) * 1344295889363713715444309928446416054022067573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH4)) = q11EdgeS000G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 3 2 q11EdgeS000G019082P05LogH4 q11EdgeS000G019082P05LogH3 q11EdgeS000G019082P05LogH4_exact hBridge32
theorem q11EdgeS000G019082P05LogH2_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 2 4 = q11EdgeS000G019082P05LogH2 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH2 = N3.frac (1880756343442261258023149662180971681322826168509523058500876469088) (9361505417879379508686097658801012091324420511096140857971321729065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH3 = N3.frac (192986832252918467950964829282554066698683695) (1344295889363713715444309928446416054022067573) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1344295889363713715444309928446416054022067573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1872301083575875901737219531760202418264884102219228171594264345813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (192986832252918467950964829282554066698683695 : Int) * (1872301083575875901737219531760202418264884102219228171594264345813 : Int) = (1691051973277071257186026084153852611588413258058977381322424655 : Int) * 1392774536015340518881 * 1344295889363713715444309928446416054022067573 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH3) = N3.frac (1691051973277071257186026084153852611588413258058977381322424655) (1872301083575875901737219531760202418264884102219228171594264345813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1872301083575875901737219531760202418264884102219228171594264345813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9361505417879379508686097658801012091324420511096140857971321729065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1872301083575875901737219531760202418264884102219228171594264345813 + (1691051973277071257186026084153852611588413258058977381322424655 : Int) * 5) * (9361505417879379508686097658801012091324420511096140857971321729065 : Int) = (1880756343442261258023149662180971681322826168509523058500876469088 : Int) * 5 * 1872301083575875901737219531760202418264884102219228171594264345813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH3)) = N3.frac (1880756343442261258023149662180971681322826168509523058500876469088) (9361505417879379508686097658801012091324420511096140857971321729065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9361505417879379508686097658801012091324420511096140857971321729065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9361505417879379508686097658801012091324420511096140857971321729065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1880756343442261258023149662180971681322826168509523058500876469088 : Int) * 9361505417879379508686097658801012091324420511096140857971321729065 = (1880756343442261258023149662180971681322826168509523058500876469088 : Int) * 9361505417879379508686097658801012091324420511096140857971321729065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH3)) = q11EdgeS000G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 2 3 q11EdgeS000G019082P05LogH3 q11EdgeS000G019082P05LogH2 q11EdgeS000G019082P05LogH3_exact hBridge32
theorem q11EdgeS000G019082P05LogH1_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 1 5 = q11EdgeS000G019082P05LogH1 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH1 = N3.frac (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307) (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH2 = N3.frac (1880756343442261258023149662180971681322826168509523058500876469088) (9361505417879379508686097658801012091324420511096140857971321729065) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9361505417879379508686097658801012091324420511096140857971321729065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (1880756343442261258023149662180971681322826168509523058500876469088 : Int) * (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) = (16480174780335605900267020814488426066227627467374007629935285361726894648701052147552 : Int) * 1392774536015340518881 * 9361505417879379508686097658801012091324420511096140857971321729065 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH2) = N3.frac (16480174780335605900267020814488426066227627467374007629935285361726894648701052147552) (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 + (16480174780335605900267020814488426066227627467374007629935285361726894648701052147552 : Int) * 3) * (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) = (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307 : Int) * 3 * 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH2)) = N3.frac (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307) (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307 : Int) * 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 = (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307 : Int) * 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH2)) = q11EdgeS000G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 1 4 q11EdgeS000G019082P05LogH2 q11EdgeS000G019082P05LogH1 q11EdgeS000G019082P05LogH2_exact hBridge32
theorem q11EdgeS000G019082P05LogH0_exact : hsum (q11EdgeS000G019082P05LogY ^ 2) 0 6 = q11EdgeS000G019082P05LogH0 := by
  have hBridge1 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt2 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge6 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge8 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P05LogH0 = N3.frac (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868) (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P05LogH1 = N3.frac (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307) (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265) := rfl
  have hInt19 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8762525160581250529 : Int) * (4362635629711018689165517038388098264886829702340601342296103132476116124375783451806307 : Int) * (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) = (38227704471791029060646840183490740237744785243164282041017762936664500659314791368323266460335981949286403 : Int) * 1392774536015340518881 * 13038466364792049249795750052720829516461806224619682003998503541343167689181247198976265 := rfl
  have hBridge23 : ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH1) = N3.frac (38227704471791029060646840183490740237744785243164282041017762936664500659314791368323266460335981949286403) (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 + (38227704471791029060646840183490740237744785243164282041017762936664500659314791368323266460335981949286403 : Int) * 1) * (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) = (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868 : Int) * 1 * 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH1)) = N3.frac (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868) (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868 : Int) * 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 = (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868 : Int) * 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P05LogY ^ 2) * q11EdgeS000G019082P05LogH1)) = q11EdgeS000G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 0 5 q11EdgeS000G019082P05LogH1 q11EdgeS000G019082P05LogH0 q11EdgeS000G019082P05LogH1_exact hBridge32
theorem q11EdgeS000G019082P05LogP0_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P05LogP0 := by
  have hBridge1 : q11EdgeS000G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P05LogP1_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P05LogP1 := by
  have hBridge1 : q11EdgeS000G019082P05LogP1 = N3.frac (8762525160581250529) (1392774536015340518881) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8762525160581250529 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 1 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP0 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8762525160581250529 : Int) * 1392774536015340518881 = (8762525160581250529 : Int) * 1392774536015340518881 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP0 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 0 q11EdgeS000G019082P05LogP0 q11EdgeS000G019082P05LogP1 q11EdgeS000G019082P05LogP0_exact hBridge19
theorem q11EdgeS000G019082P05LogP2_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P05LogP2 := by
  have hBridge1 : q11EdgeS000G019082P05LogP2 = N3.frac (76781847189819470369589471457462779841) (1939820908172747064133203359951538317492161) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP1 = N3.frac (8762525160581250529) (1392774536015340518881) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1939820908172747064133203359951538317492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8762525160581250529 : Int) * (8762525160581250529 : Int) * (1939820908172747064133203359951538317492161 : Int) = (76781847189819470369589471457462779841 : Int) * 1392774536015340518881 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP1 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (76781847189819470369589471457462779841) (1939820908172747064133203359951538317492161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1939820908172747064133203359951538317492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1939820908172747064133203359951538317492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76781847189819470369589471457462779841 : Int) * 1939820908172747064133203359951538317492161 = (76781847189819470369589471457462779841 : Int) * 1939820908172747064133203359951538317492161 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP1 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 1 q11EdgeS000G019082P05LogP1 q11EdgeS000G019082P05LogP2 q11EdgeS000G019082P05LogP1_exact hBridge19
theorem q11EdgeS000G019082P05LogP3_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P05LogP3 := by
  have hBridge1 : q11EdgeS000G019082P05LogP3 = N3.frac (672802867876697894268081973083943183917783941340391785889) (2701733165333154259361067145397117486673714433216779468389991841) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP2 = N3.frac (76781847189819470369589471457462779841) (1939820908172747064133203359951538317492161) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (1939820908172747064133203359951538317492161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2701733165333154259361067145397117486673714433216779468389991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76781847189819470369589471457462779841 : Int) * (8762525160581250529 : Int) * (2701733165333154259361067145397117486673714433216779468389991841 : Int) = (672802867876697894268081973083943183917783941340391785889 : Int) * 1939820908172747064133203359951538317492161 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP2 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (672802867876697894268081973083943183917783941340391785889) (2701733165333154259361067145397117486673714433216779468389991841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2701733165333154259361067145397117486673714433216779468389991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2701733165333154259361067145397117486673714433216779468389991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672802867876697894268081973083943183917783941340391785889 : Int) * 2701733165333154259361067145397117486673714433216779468389991841 = (672802867876697894268081973083943183917783941340391785889 : Int) * 2701733165333154259361067145397117486673714433216779468389991841 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP2 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 2 q11EdgeS000G019082P05LogP2 q11EdgeS000G019082P05LogP3 q11EdgeS000G019082P05LogP2_exact hBridge19
theorem q11EdgeS000G019082P05LogP4_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P05LogP4 := by
  have hBridge1 : q11EdgeS000G019082P05LogP4 = N3.frac (5895452057880788099109135831907003655760494894497303356521503161855235985281) (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP3 = N3.frac (672802867876697894268081973083943183917783941340391785889) (2701733165333154259361067145397117486673714433216779468389991841) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (2701733165333154259361067145397117486673714433216779468389991841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672802867876697894268081973083943183917783941340391785889 : Int) * (8762525160581250529 : Int) * (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 : Int) = (5895452057880788099109135831907003655760494894497303356521503161855235985281 : Int) * 2701733165333154259361067145397117486673714433216779468389991841 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP3 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (5895452057880788099109135831907003655760494894497303356521503161855235985281) (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5895452057880788099109135831907003655760494894497303356521503161855235985281 : Int) * 3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 = (5895452057880788099109135831907003655760494894497303356521503161855235985281 : Int) * 3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP3 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 3 q11EdgeS000G019082P05LogP3 q11EdgeS000G019082P05LogP4 q11EdgeS000G019082P05LogP3_exact hBridge19
theorem q11EdgeS000G019082P05LogP5_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P05LogP5 := by
  have hBridge1 : q11EdgeS000G019082P05LogP5 = N3.frac (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649) (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP4 = N3.frac (5895452057880788099109135831907003655760494894497303356521503161855235985281) (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5895452057880788099109135831907003655760494894497303356521503161855235985281 : Int) * (8762525160581250529 : Int) * (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 : Int) = (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649 : Int) * 3762905155784141197632251097466328864779742056167296393650361772393410588508296449921 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP4 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649) (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649 : Int) * 5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 = (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649 : Int) * 5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP4 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 4 q11EdgeS000G019082P05LogP4 q11EdgeS000G019082P05LogP5 q11EdgeS000G019082P05LogP4_exact hBridge19
theorem q11EdgeS000G019082P05LogP6_exact : (q11EdgeS000G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P05LogP6 := by
  have hBridge1 : q11EdgeS000G019082P05LogP6 = N3.frac (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321) (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281) := rfl
  have hBridge2 : q11EdgeS000G019082P05LogP5 = N3.frac (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649) (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401) := rfl
  have hBridge3 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hInt4 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge8 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge10 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge9.trans hBridge8
  have hInt11 : (5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51659046990180916626409723014486739944842116400799887768400478301827656911465680707824417463649 : Int) * (8762525160581250529 : Int) * (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 : Int) = (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321 : Int) * 5240878482416989890280461685311804460722227173690001101959800136598886625149011259882164854971158371458401 * 1392774536015340518881 := rfl
  have hBridge15 : (q11EdgeS000G019082P05LogP5 * (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321) (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321 : Int) * 7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 = (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321 : Int) * 7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 := rfl
  have hBridge19 : (q11EdgeS000G019082P05LogP5 * (q11EdgeS000G019082P05LogY ^ 2)) = q11EdgeS000G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05LogY ^ 2) 5 q11EdgeS000G019082P05LogP5 q11EdgeS000G019082P05LogP6 q11EdgeS000G019082P05LogP5_exact hBridge19
def q11EdgeS000G019082P05LogPositive : QI := ⟨((468456840979 : Rat) / 549755813888), ((117114210245 : Rat) / 137438953472)⟩
theorem q11EdgeS000G019082P05LogPositive_exact : logPos q11EdgeS000G019082P05LogArgument q11EdgeS000G019082P05LogK = q11EdgeS000G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P05LogArgument q11EdgeS000G019082P05LogK q11EdgeS000G019082P05LogDown q11EdgeS000G019082P05LogUp q11EdgeS000G019082P05LogY q11EdgeS000G019082P05LogH0 q11EdgeS000G019082P05LogP6 q11EdgeS000G019082P05LogPositive
    q11EdgeS000G019082P05LogDown_exact q11EdgeS000G019082P05LogUp_exact q11EdgeS000G019082P05LogY_exact q11EdgeS000G019082P05LogH0_exact q11EdgeS000G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05LogDown = N3.frac (20140025457) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G019082P05LogUp = N3.frac (1288961629249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P05LogY = N3.frac (2960156273) (37319894641) := rfl
  have hBridge7 : q11EdgeS000G019082P05LogH0 = N3.frac (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868) (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465) := rfl
  have hBridge8 : q11EdgeS000G019082P05LogP6 = N3.frac (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321) (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (20140025457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20140025456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (37319894641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37319894640 rfl
  have hInt15 : (0 : Int) * 37319894641 ≤ (2960156273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2960156273 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2960156273 : Int) * (18197871646046660998882446579788893196640261942079018100331725236251806656800638806860024488935399739052645868 : Int) * (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) = (53868543908293859206546320232749487211761693912208368091377499839003192482711569074533936923855742629319252743407729964 : Int) * 37319894641 * 18159643941574869969821799739605402456402517156835853818290707473315142156141324015491701222475063757103359465 := rfl
  have hBridge21 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0) = N3.frac (53868543908293859206546320232749487211761693912208368091377499839003192482711569074533936923855742629319252743407729964) (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (53868543908293859206546320232749487211761693912208368091377499839003192482711569074533936923855742629319252743407729964 : Int) * (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) = (107737087816587718413092640465498974423523387824416736182754999678006384965423138149067873847711485258638505486815459928 : Int) * 1 * 677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) = N3.frac (107737087816587718413092640465498974423523387824416736182754999678006384965423138149067873847711485258638505486815459928) (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (272411424393901298283868293176836808375197545422355694368395320003983518765871654838235159468084838217760742285284245563702903152427123121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2960156273 : Int) * (452663699023109403281456033977876650125969949446082571675229954864322325167356266925457999964335784998702819520321 : Int) * (272411424393901298283868293176836808375197545422355694368395320003983518765871654838235159468084838217760742285284245563702903152427123121 : Int) = (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 37319894641 * 7299362096661105048264605393552960013974052993424572041475912054249776057557001687737834347228666341983329777784734812046569281 := rfl
  have hBridge31 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) = N3.frac (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633) (272411424393901298283868293176836808375197545422355694368395320003983518765871654838235159468084838217760742285284245563702903152427123121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (37319894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2960156273 : Int) * (2960156273 : Int) * (1392774536015340518881 : Int) = (8762525160581250529 : Int) * 37319894641 * 37319894641 := rfl
  have hBridge36 : (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) = N3.frac (8762525160581250529) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082P05LogY ^ 2) = (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogY) := pow_two q11EdgeS000G019082P05LogY
  have hBridge38 : (q11EdgeS000G019082P05LogY ^ 2) = N3.frac (8762525160581250529) (1392774536015340518881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1392774536015340518881 - (8762525160581250529 : Int) * 1) * (1392774536015340518881 : Int) = (1384012010854759268352 : Int) * 1 * 1392774536015340518881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2)) = N3.frac (1384012010854759268352) (1392774536015340518881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (272411424393901298283868293176836808375197545422355694368395320003983518765871654838235159468084838217760742285284245563702903152427123121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1392774536015340518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (270697570572944418185936924648097132442308555192162338106010814176031563818363072067299362531997371353828897685368022204367917081985810432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1384012010854759268352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 1392774536015340518881 * (270697570572944418185936924648097132442308555192162338106010814176031563818363072067299362531997371353828897685368022204367917081985810432 : Int) = (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 272411424393901298283868293176836808375197545422355694368395320003983518765871654838235159468084838217760742285284245563702903152427123121 * (1384012010854759268352 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))) = N3.frac (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633) (270697570572944418185936924648097132442308555192162338106010814176031563818363072067299362531997371353828897685368022204367917081985810432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (270697570572944418185936924648097132442308555192162338106010814176031563818363072067299362531997371353828897685368022204367917081985810432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * (135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 : Int) = (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 1 * 270697570572944418185936924648097132442308555192162338106010814176031563818363072067299362531997371353828897685368022204367917081985810432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2)))) = N3.frac (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633) (135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G019082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G019082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G019082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288961629249 : Int) * 17179869184 - (20140025457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288961629248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (20140025457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1288961629248 : Int) = (1 : Int) * 1099511627776 * (20140025457 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) / q11EdgeS000G019082P05LogDown) = N3.frac (1) (1288961629248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((107737087816587718413092640465498974423523387824416736182754999678006384965423138149067873847711485258638505486815459928 : Int) * 135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 - (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065) * (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) = (24851570592110344661425444017141843184483410480777291351087309510869613855511566642367851181911351790547057381229566094285959824273321303661 : Int) * 677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 * 135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) = N3.frac (24851570592110344661425444017141843184483410480777291351087309510869613855511566642367851181911351790547057381229566094285959824273321303661) (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24851570592110344661425444017141843184483410480777291351087309510869613855511566642367851181911351790547057381229566094285959824273321303661 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) * (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Int) = (12703874300693451624523663957401529249477204473425876975980176477307083745538137299463289047813339296190674790985870313543283710904273494191635307823083741 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogK : Rat) * L2.lo)) = N3.frac (12703874300693451624523663957401529249477204473425876975980176477307083745538137299463289047813339296190674790985870313543283710904273494191635307823083741) (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((107737087816587718413092640465498974423523387824416736182754999678006384965423138149067873847711485258638505486815459928 : Int) * 135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 + (1339955288222641272088888863553312709090616186062314199820404069609130594738095428365256921992462350242289448065865059123633 : Int) * 677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065) * (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) = (24851570592113439958141238318480368517758218633135290674477113456671198988912363734041696182350875534036859969258625782910991972559896895891 : Int) * 677715998617648106887024415827074854587344536180308937429886761613472424257131783364393341432620280664854990580950127065 * 135348785286472209092968462324048566221154277596081169053005407088015781909181536033649681265998685676914448842684011102183958540992905216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) = N3.frac (24851570592113439958141238318480368517758218633135290674477113456671198988912363734041696182350875534036859969258625782910991972559896895891) (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288961629248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24851570592113439958141238318480368517758218633135290674477113456671198988912363734041696182350875534036859969258625782910991972559896895891 : Int) * 1288961629248 + (1 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) * (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) = (24851570592234721960226187477960205277455334936960149022742893275231110402833747578007621936697218294550746048135371337957974007407864373651 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 * 1288961629248 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) / q11EdgeS000G019082P05LogDown)) = N3.frac (24851570592234721960226187477960205277455334936960149022742893275231110402833747578007621936697218294550746048135371337957974007407864373651) (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24851570592234721960226187477960205277455334936960149022742893275231110402833747578007621936697218294550746048135371337957974007407864373651 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480) * (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Int) = (12703874300705313168079598034456910785433997593826032402543536401145219493216741633419666933907525237707794584760287592369887635803169053770819122073538339 : Int) * 156327847005875401502378573984276093985433190623473750256221245186658228105104674118865381862228481956836188413300032823022472114846805524480 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) / q11EdgeS000G019082P05LogDown)) + ((q11EdgeS000G019082P05LogK : Rat) * L2.hi)) = N3.frac (12703874300705313168079598034456910785433997593826032402543536401145219493216741633419666933907525237707794584760287592369887635803169053770819122073538339) (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936913681958 : Int) * 14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 ≤ (12703874300693451624523663957401529249477204473425876975980176477307083745538137299463289047813339296190674790985870313543283710904273494191635307823083741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7235855769628801403687883265966161320337232233355969480853124417241263050173080115671789724600223214377784719903897902221109311655834587913631094869590016 rfl
  have hInt114 : (12703874300693451624523663957401529249477204473425876975980176477307083745538137299463289047813339296190674790985870313543283710904273494191635307823083741 : Int) * 1099511627776 < ((936913681958 : Int)+1) * 14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7672729493230104531826430811818958116444955287956148120181158761723182836925678020969272235832638300365656710502675662596555036455013412086368905130409983 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogK : Rat) * L2.lo))) = N3.frac (936913681958) 1099511627776 := root129_rdn_cert (936913681958 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936913681960 : Int)-1) * 14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 < (12703874300705313168079598034456910785433997593826032402543536401145219493216741633419666933907525237707794584760287592369887635803169053770819122073538339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5369175569890895835484334688769719299608290256123351338850862713633881679299681695419027171270885123733316477997065057018557901071771759943391489833304063 rfl
  have hInt118 : (12703874300705313168079598034456910785433997593826032402543536401145219493216741633419666933907525237707794584760287592369887635803169053770819122073538339 : Int) * 1099511627776 ≤ (936913681960 : Int) * 14908585262858905935514314077785119436782187521312117601034283178964445887098758136641061960432861514743441430406573564817664348110848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9539409692968010100029979389015400137173897265188766262183420465330564207799076441222034789161976391010124952409508507799106447039076240056608510166695936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) / q11EdgeS000G019082P05LogDown)) + ((q11EdgeS000G019082P05LogK : Rat) * L2.hi))) = N3.frac (936913681960) 1099511627776 := root129_rup_cert (936913681960 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082P05LogPositive.lo = N3.frac (468456840979) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G019082P05LogPositive.hi = N3.frac (117114210245) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936913681958 : Int) * 549755813888 = (468456840979 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogK : Rat) * L2.lo))) = q11EdgeS000G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936913681960 : Int) * 137438953472 = (117114210245 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P05LogY * q11EdgeS000G019082P05LogP6) / ((1 : Rat) - (q11EdgeS000G019082P05LogY ^ 2))))) + ((q11EdgeS000G019082P05LogUp - q11EdgeS000G019082P05LogDown) / q11EdgeS000G019082P05LogDown)) + ((q11EdgeS000G019082P05LogK : Rat) * L2.hi))) = q11EdgeS000G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082P05LogValue : QI := ⟨((468456840979 : Rat) / 549755813888), ((117114210245 : Rat) / 137438953472)⟩
theorem q11EdgeS000G019082P05LogValue_exact : logI q11EdgeS000G019082P05LogArgument = q11EdgeS000G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P05LogArgument q11EdgeS000G019082P05LogK q11EdgeS000G019082P05LogPositive q11EdgeS000G019082P05LogValue q11EdgeS000G019082P05LogK_exact q11EdgeS000G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05LogArgument = N3.frac (57267010633544512057773266488209998945369) (24424987777281993369065522770972506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24424987777281993369065522770972506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24424987777281993369065522770972506249999 rfl
  have hInt7 : (0 : Int) * 24424987777281993369065522770972506250000 < (57267010633544512057773266488209998945369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57267010633544512057773266488209998945368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P05LogPositive.lo = N3.frac (468456840979) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G019082P05LogPositive.hi = N3.frac (117114210245) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G019082P05LogValue.lo = N3.frac (468456840979) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G019082P05LogValue.hi = N3.frac (117114210245) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468456840979 : Int) * 549755813888 = (468456840979 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G019082P05LogPositive.lo = q11EdgeS000G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117114210245 : Int) * 137438953472 = (117114210245 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G019082P05LogPositive.hi = q11EdgeS000G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P05AtanMagnitude : Rat := ((239245412107247650213 : Rat) / 5351954706250000000)
def q11EdgeS000G019082P05AtanReduced : Rat := ((5351954706250000000 : Rat) / 239245412107247650213)
def q11EdgeS000G019082P05AtanRatio : Rat := ((5351954706250000000 : Rat) / 239245412107247650213)
def q11EdgeS000G019082P05AtanDown : Rat := ((24596235217 : Rat) / 1099511627776)
def q11EdgeS000G019082P05AtanUp : Rat := ((12298117609 : Rat) / 549755813888)
def q11EdgeS000G019082P05AtanIndex : Nat := 0
theorem q11EdgeS000G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P05AtanArgument = q11EdgeS000G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P05AtanArgument = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt5 : (0 : Int) * 5351954706250000000 ≤ (239245412107247650213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239245412107247650213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P05AtanMagnitude = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hInt8 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239245412107247650213 : Int) * 5351954706250000000 = (239245412107247650213 : Int) * 5351954706250000000 := rfl
  have hBridge11 : q11EdgeS000G019082P05AtanArgument = q11EdgeS000G019082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P05AtanMagnitude = q11EdgeS000G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P05AtanMagnitude = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt5 : (1 : Int) * 5351954706250000000 < (239245412107247650213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233893457400997650212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5351954706250000000 * (239245412107247650213 : Int) = (5351954706250000000 : Int) * 1 * (239245412107247650213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P05AtanMagnitude) = N3.frac (5351954706250000000) (239245412107247650213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P05AtanReduced = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hInt14 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5351954706250000000 : Int) * 239245412107247650213 = (5351954706250000000 : Int) * 239245412107247650213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P05AtanMagnitude) = q11EdgeS000G019082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P05AtanIndex_exact : atIdx q11EdgeS000G019082P05AtanReduced = q11EdgeS000G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P05AtanReduced = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239245412107247650213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239245412107247650212 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5351954706250000000 : Int) * 8 < (1 : Int) * 239245412107247650213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196429774457247650212 rfl
  have hBridge13 : q11EdgeS000G019082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P05AtanIndex]
theorem q11EdgeS000G019082P05AtanRatio_exact : (q11EdgeS000G019082P05AtanReduced - (q11EdgeS000G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P05AtanReduced * ((q11EdgeS000G019082P05AtanIndex : Rat) / 4)) = q11EdgeS000G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P05AtanReduced = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5351954706250000000 : Int) * 1 - (0 : Int) * 239245412107247650213) * (239245412107247650213 : Int) = (5351954706250000000 : Int) * 239245412107247650213 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P05AtanReduced - ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5351954706250000000) (239245412107247650213) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5351954706250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239245412107247650213 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P05AtanReduced * ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P05AtanReduced * ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5351954706250000000 : Int) * 1 * (239245412107247650213 : Int) = (5351954706250000000 : Int) * 239245412107247650213 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P05AtanReduced - ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P05AtanReduced * ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5351954706250000000) (239245412107247650213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P05AtanRatio = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hInt35 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239245412107247650213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5351954706250000000 : Int) * 239245412107247650213 = (5351954706250000000 : Int) * 239245412107247650213 := rfl
  have hBridge38 : ((q11EdgeS000G019082P05AtanReduced - ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P05AtanReduced * ((q11EdgeS000G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P05AtanDown_exact : rdn q11EdgeS000G019082P05AtanRatio = q11EdgeS000G019082P05AtanDown := by
  have hBridge1 : q11EdgeS000G019082P05AtanRatio = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hInt2 : 0 < (239245412107247650213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24596235217 : Int) * 239245412107247650213 ≤ (5351954706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74398585690511848779 rfl
  have hInt4 : (5351954706250000000 : Int) * 1099511627776 < ((24596235217 : Int)+1) * 239245412107247650213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164846826416735801433 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P05AtanRatio) = N3.frac (24596235217) 1099511627776 := root129_rdn_cert (24596235217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24596235217 : Int) * 1099511627776 = (24596235217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P05AtanRatio) = q11EdgeS000G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P05AtanUp_exact : rup q11EdgeS000G019082P05AtanRatio = q11EdgeS000G019082P05AtanUp := by
  have hBridge1 : q11EdgeS000G019082P05AtanRatio = N3.frac (5351954706250000000) (239245412107247650213) := rfl
  have hInt2 : 0 < (239245412107247650213 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24596235218 : Int)-1) * 239245412107247650213 < (5351954706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74398585690511848778 rfl
  have hInt4 : (5351954706250000000 : Int) * 1099511627776 ≤ (24596235218 : Int) * 239245412107247650213 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164846826416735801434 rfl
  have hBridge5 : (rup q11EdgeS000G019082P05AtanRatio) = N3.frac (24596235218) 1099511627776 := root129_rup_cert (24596235218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P05AtanUp = N3.frac (12298117609) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24596235218 : Int) * 549755813888 = (12298117609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P05AtanRatio) = q11EdgeS000G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P05AtanH0 : Rat := ((8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G019082P05AtanH1 : Rat := ((2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G019082P05AtanH2 : Rat := ((1223987521206292839710071813832033352634699939310213697518818105552440523813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G019082P05AtanH3 : Rat := ((144632369691129442079372993050734447850572869323519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G019082P05AtanH4 : Rat := ((13292739242679271002434135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P05AtanP1 : Rat := ((604974786849991037089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P05AtanP2 : Rat := ((365994492724192088252156439039633773593921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P05AtanP3 : Rat := ((221417440224088704052739953679623552658322326267753533535935969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P05AtanP4 : Rat := ((133951968704438695424988508308698601910197325624014369622817538823932189540608154241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P05AtanP5 : Rat := ((81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P05AtanP6 : Rat := ((49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P05AtanH6_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 6 0 = q11EdgeS000G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P05AtanH5_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 5 1 = q11EdgeS000G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-604974786849991037089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH6)) = q11EdgeS000G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 5 0 q11EdgeS000G019082P05AtanH6 q11EdgeS000G019082P05AtanH5 q11EdgeS000G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7790b1ff3d5c4c7a : q11EdgeS000G019082P05AtanH4 = N3.frac (13292739242679271002434135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanH4_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 4 2 = q11EdgeS000G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH4 = N3.frac (13292739242679271002434135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7790b1ff3d5c4c7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-604974786849991037089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-604974786849991037089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH5) = N3.frac (-604974786849991037089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-604974786849991037089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292739242679271002434135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH5)) = N3.frac (13292739242679271002434135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292739242679271002434135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292739242679271002434135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH5)) = q11EdgeS000G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 4 1 q11EdgeS000G019082P05AtanH5 q11EdgeS000G019082P05AtanH4 q11EdgeS000G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_83e65cfa01a533d0 : q11EdgeS000G019082P05AtanH3 = N3.frac (144632369691129442079372993050734447850572869323519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanH3_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 3 3 = q11EdgeS000G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH3 = N3.frac (144632369691129442079372993050734447850572869323519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83e65cfa01a533d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH4 = N3.frac (13292739242679271002434135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7790b1ff3d5c4c7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-604974786849991037089 : Int) * (13292739242679271002434135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8041772089992403255972198311081585052064633015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH4) = N3.frac (-8041772089992403255972198311081585052064633015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8041772089992403255972198311081585052064633015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144632369691129442079372993050734447850572869323519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH4)) = N3.frac (144632369691129442079372993050734447850572869323519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144632369691129442079372993050734447850572869323519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144632369691129442079372993050734447850572869323519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH4)) = q11EdgeS000G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 3 2 q11EdgeS000G019082P05AtanH4 q11EdgeS000G019082P05AtanH3 q11EdgeS000G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27376130e30795d5 : q11EdgeS000G019082P05AtanH2 = N3.frac (1223987521206292839710071813832033352634699939310213697518818105552440523813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanH2_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 2 4 = q11EdgeS000G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH2 = N3.frac (1223987521206292839710071813832033352634699939310213697518818105552440523813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27376130e30795d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH3 = N3.frac (144632369691129442079372993050734447850572869323519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83e65cfa01a533d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-604974786849991037089 : Int) * (144632369691129442079372993050734447850572869323519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-87498937025500138230670836561835766749280244918048091890998388668996191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH3) = N3.frac (-87498937025500138230670836561835766749280244918048091890998388668996191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-87498937025500138230670836561835766749280244918048091890998388668996191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223987521206292839710071813832033352634699939310213697518818105552440523813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH3)) = N3.frac (1223987521206292839710071813832033352634699939310213697518818105552440523813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223987521206292839710071813832033352634699939310213697518818105552440523813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223987521206292839710071813832033352634699939310213697518818105552440523813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH3)) = q11EdgeS000G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 2 3 q11EdgeS000G019082P05AtanH3 q11EdgeS000G019082P05AtanH2 q11EdgeS000G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8252849cdfb09f6b : q11EdgeS000G019082P05AtanH1 = N3.frac (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanH1_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 1 5 = q11EdgeS000G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH1 = N3.frac (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8252849cdfb09f6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH2 = N3.frac (1223987521206292839710071813832033352634699939310213697518818105552440523813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27376130e30795d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-604974786849991037089 : Int) * (1223987521206292839710071813832033352634699939310213697518818105552440523813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-740481589748825895091064228755865000572797496614015771253329614423746665303566769128802270700357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH2) = N3.frac (-740481589748825895091064228755865000572797496614015771253329614423746665303566769128802270700357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-740481589748825895091064228755865000572797496614015771253329614423746665303566769128802270700357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH2)) = N3.frac (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH2)) = q11EdgeS000G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 1 4 q11EdgeS000G019082P05AtanH2 q11EdgeS000G019082P05AtanH1 q11EdgeS000G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b172a16e436be849 : q11EdgeS000G019082P05AtanH0 = N3.frac (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanH0_exact : hsum (-q11EdgeS000G019082P05AtanDown ^ 2) 0 6 = q11EdgeS000G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge8 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (-604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P05AtanH0 = N3.frac (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b172a16e436be849
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P05AtanH1 = N3.frac (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8252849cdfb09f6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-604974786849991037089 : Int) * (2466324544898902319271159006397076827365550925825319933517579727420240036611336268507392408141044923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1492064165853114579952647022882044019115507232953729247315439826379830172540747083462887305615871153167203418688908149147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH1) = N3.frac (-1492064165853114579952647022882044019115507232953729247315439826379830172540747083462887305615871153167203418688908149147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1492064165853114579952647022882044019115507232953729247315439826379830172540747083462887305615871153167203418688908149147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH1)) = N3.frac (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P05AtanDown ^ 2)) * q11EdgeS000G019082P05AtanH1)) = q11EdgeS000G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P05AtanDown ^ 2) 0 5 q11EdgeS000G019082P05AtanH1 q11EdgeS000G019082P05AtanH0 q11EdgeS000G019082P05AtanH1_exact hBridge33
theorem q11EdgeS000G019082P05AtanP0_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03086f9d0016f70f : q11EdgeS000G019082P05AtanP1 = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP1_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP1 = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03086f9d0016f70f
  have hBridge2 : q11EdgeS000G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP0 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (604974786849991037089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (604974786849991037089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP0 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 0 q11EdgeS000G019082P05AtanP0 q11EdgeS000G019082P05AtanP1 q11EdgeS000G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_adecc1cfc91c54b1 : q11EdgeS000G019082P05AtanP2 = N3.frac (365994492724192088252156439039633773593921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP2_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP2 = N3.frac (365994492724192088252156439039633773593921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adecc1cfc91c54b1
  have hBridge2 : q11EdgeS000G019082P05AtanP1 = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_03086f9d0016f70f
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (604974786849991037089 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (365994492724192088252156439039633773593921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP1 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (365994492724192088252156439039633773593921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365994492724192088252156439039633773593921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (365994492724192088252156439039633773593921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP1 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 1 q11EdgeS000G019082P05AtanP1 q11EdgeS000G019082P05AtanP2 q11EdgeS000G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a5d968f648dd2d6f : q11EdgeS000G019082P05AtanP3 = N3.frac (221417440224088704052739953679623552658322326267753533535935969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP3_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP3 = N3.frac (221417440224088704052739953679623552658322326267753533535935969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5d968f648dd2d6f
  have hBridge2 : q11EdgeS000G019082P05AtanP2 = N3.frac (365994492724192088252156439039633773593921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adecc1cfc91c54b1
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365994492724192088252156439039633773593921 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (221417440224088704052739953679623552658322326267753533535935969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP2 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (221417440224088704052739953679623552658322326267753533535935969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221417440224088704052739953679623552658322326267753533535935969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (221417440224088704052739953679623552658322326267753533535935969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP2 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 2 q11EdgeS000G019082P05AtanP2 q11EdgeS000G019082P05AtanP3 q11EdgeS000G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3614e59f356992fc : q11EdgeS000G019082P05AtanP4 = N3.frac (133951968704438695424988508308698601910197325624014369622817538823932189540608154241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP4_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP4 = N3.frac (133951968704438695424988508308698601910197325624014369622817538823932189540608154241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3614e59f356992fc
  have hBridge2 : q11EdgeS000G019082P05AtanP3 = N3.frac (221417440224088704052739953679623552658322326267753533535935969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a5d968f648dd2d6f
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221417440224088704052739953679623552658322326267753533535935969 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (133951968704438695424988508308698601910197325624014369622817538823932189540608154241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP3 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (133951968704438695424988508308698601910197325624014369622817538823932189540608154241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133951968704438695424988508308698601910197325624014369622817538823932189540608154241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (133951968704438695424988508308698601910197325624014369622817538823932189540608154241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP3 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 3 q11EdgeS000G019082P05AtanP3 q11EdgeS000G019082P05AtanP4 q11EdgeS000G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d70fdcedc16cce39 : q11EdgeS000G019082P05AtanP5 = N3.frac (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP5_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP5 = N3.frac (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d70fdcedc16cce39
  have hBridge2 : q11EdgeS000G019082P05AtanP4 = N3.frac (133951968704438695424988508308698601910197325624014369622817538823932189540608154241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3614e59f356992fc
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133951968704438695424988508308698601910197325624014369622817538823932189540608154241 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP4 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP4 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 4 q11EdgeS000G019082P05AtanP4 q11EdgeS000G019082P05AtanP5 q11EdgeS000G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96df6151cd41d7ee : q11EdgeS000G019082P05AtanP6 = N3.frac (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanP6_exact : (q11EdgeS000G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P05AtanP6 = N3.frac (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96df6151cd41d7ee
  have hBridge2 : q11EdgeS000G019082P05AtanP5 = N3.frac (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d70fdcedc16cce39
  have hBridge3 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24596235217 : Int) * (24596235217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (604974786849991037089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P05AtanDown ^ 2) = (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanDown) := pow_two q11EdgeS000G019082P05AtanDown
  have hBridge10 : (q11EdgeS000G019082P05AtanDown ^ 2) = N3.frac (604974786849991037089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81037563715104469814050720308422340412338636284733390975279149386192325629013499582436010929077663644449 : Int) * (604974786849991037089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P05AtanP5 * (q11EdgeS000G019082P05AtanDown ^ 2)) = N3.frac (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P05AtanP5 * (q11EdgeS000G019082P05AtanDown ^ 2)) = q11EdgeS000G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P05AtanDown ^ 2) 5 q11EdgeS000G019082P05AtanP5 q11EdgeS000G019082P05AtanP6 q11EdgeS000G019082P05AtanP5_exact hBridge19
def q11EdgeS000G019082P05AtanSeries : QI := ⟨((3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Rat) / (45045 * 2 ^ 520)), ((3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P05AtanShifted : QI := ⟨((3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Rat) / (45045 * 2 ^ 520)), ((3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P05AtanPositive : QI := ⟨((4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G019082P05AtanValue : QI := ⟨((1702516692573 : Rat) / 1099511627776), ((1702516692575 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_940f8895e15efa8f : q11EdgeS000G019082P05AtanSeries.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_515d56ee19421f74 : q11EdgeS000G019082P05AtanSeries.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanSeries_exact : atser q11EdgeS000G019082P05AtanRatio = q11EdgeS000G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P05AtanRatio q11EdgeS000G019082P05AtanDown q11EdgeS000G019082P05AtanUp q11EdgeS000G019082P05AtanH0 q11EdgeS000G019082P05AtanP6 q11EdgeS000G019082P05AtanSeries
    q11EdgeS000G019082P05AtanDown_exact q11EdgeS000G019082P05AtanUp_exact q11EdgeS000G019082P05AtanH0_exact q11EdgeS000G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05AtanDown = N3.frac (24596235217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P05AtanUp = N3.frac (12298117609) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P05AtanH0 = N3.frac (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b172a16e436be849
  have hBridge7 : q11EdgeS000G019082P05AtanP6 = N3.frac (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96df6151cd41d7ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24596235217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24596235217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24596235217 : Int) * (8946003763405285148577807283967554100533315064920305742710919230586964180115813992308258261810061714772237287466881156398693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (220038012816883610415376540982561873652890282481549465407273652629805631948082115256233748979063846113824311903873455020167217659371381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) = N3.frac (220038012816883610415376540982561873652890282481549465407273652629805631948082115256233748979063846113824311903873455020167217659371381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24596235217 : Int) * (49025682835387894418766358342958126127577097314388731619848335583118970900302129939213293848568474119267375610284316867968961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) = N3.frac (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat)) = N3.frac (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((220038012816883610415376540982561873652890282481549465407273652629805631948082115256233748979063846113824311903873455020167217659371381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) - ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat))) = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((220038012816883610415376540982561873652890282481549465407273652629805631948082115256233748979063846113824311903873455020167217659371381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1205847226693240142558338848769908425815439635846804241496075087868345062758809444350988087432729368168277282224841981930725297811099537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3458125254883328873623462411665302538579013689327827850228499857858492884960678626265539416860724119956910705439626449933039559872214131829338724851131458433433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) + ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat))) = N3.frac (3458125254883328873623462411665302538579013689327827850228499857858492884960678626265539416860724119956910705439626449933039559872214131829338724851131458433433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12298117609 : Int) * 1099511627776 - (24596235217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P05AtanUp - q11EdgeS000G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3458125254883328873623462411665302538579013689327827850228499857858492884960678626265539416860724119956910705439626449933039559872214131829338724851131458433433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) + ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P05AtanUp - q11EdgeS000G019082P05AtanDown)) = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P05AtanSeries.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_940f8895e15efa8f
  have hBridge52 : q11EdgeS000G019082P05AtanSeries.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_515d56ee19421f74
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) - ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat))) = q11EdgeS000G019082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanH0) + ((q11EdgeS000G019082P05AtanDown * q11EdgeS000G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P05AtanUp - q11EdgeS000G019082P05AtanDown)) = q11EdgeS000G019082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c662558a3c34bacd : q11EdgeS000G019082P05AtanShifted.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c9c0161a51c3dd9 : q11EdgeS000G019082P05AtanShifted.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanShifted_exact : atanS q11EdgeS000G019082P05AtanReduced = q11EdgeS000G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P05AtanReduced q11EdgeS000G019082P05AtanRatio q11EdgeS000G019082P05AtanIndex q11EdgeS000G019082P05AtanSeries q11EdgeS000G019082P05AtanShifted
    q11EdgeS000G019082P05AtanIndex_exact q11EdgeS000G019082P05AtanRatio_exact q11EdgeS000G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05AtanSeries.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_940f8895e15efa8f
  have hBridge5 : q11EdgeS000G019082P05AtanSeries.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_515d56ee19421f74
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P05AtanSeries.lo) = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P05AtanSeries.hi) = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P05AtanShifted.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c662558a3c34bacd
  have hBridge17 : q11EdgeS000G019082P05AtanShifted.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c9c0161a51c3dd9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P05AtanSeries.lo) = q11EdgeS000G019082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P05AtanSeries.hi) = q11EdgeS000G019082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d4ac796dc31ae392 : q11EdgeS000G019082P05AtanPositive.lo = N3.frac (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c49936fd225f328 : q11EdgeS000G019082P05AtanPositive.hi = N3.frac (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P05AtanPositive_exact : atanP q11EdgeS000G019082P05AtanMagnitude = q11EdgeS000G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P05AtanMagnitude q11EdgeS000G019082P05AtanReduced q11EdgeS000G019082P05AtanShifted q11EdgeS000G019082P05AtanPositive
    q11EdgeS000G019082P05AtanReduced_exact q11EdgeS000G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05AtanMagnitude = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt7 : (1 : Int) * 5351954706250000000 < (239245412107247650213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233893457400997650212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P05AtanShifted.lo = N3.frac (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c662558a3c34bacd
  have hBridge24 : q11EdgeS000G019082P05AtanShifted.hi = N3.frac (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c9c0161a51c3dd9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3458125255023948037072446281727886585795046865570273453564843483348943610207003496240675759219043308369405701280520854045403321200539585893812265662753299411353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P05AtanShifted.hi) = N3.frac (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3458125254883328873615105890384318384391084401105852384837598861182074531567110825906611785575805570507558357993717635411633398306395976894558798537300538642023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P05AtanShifted.lo) = N3.frac (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P05AtanPositive.lo = N3.frac (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ac796dc31ae392
  have hBridge46 : q11EdgeS000G019082P05AtanPositive.hi = N3.frac (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c49936fd225f328
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P05AtanShifted.hi) = q11EdgeS000G019082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P05AtanShifted.lo) = q11EdgeS000G019082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P05AtanValue_exact : atanI q11EdgeS000G019082P05AtanArgument = q11EdgeS000G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P05AtanArgument q11EdgeS000G019082P05AtanMagnitude q11EdgeS000G019082P05AtanPositive q11EdgeS000G019082P05AtanValue
    q11EdgeS000G019082P05AtanMagnitude_exact q11EdgeS000G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05AtanArgument = N3.frac (239245412107247650213) (5351954706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt7 : (0 : Int) * 5351954706250000000 ≤ (239245412107247650213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239245412107247650213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P05AtanPositive.lo = N3.frac (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ac796dc31ae392
  have hBridge10 : q11EdgeS000G019082P05AtanPositive.hi = N3.frac (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c49936fd225f328
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702516692573 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1088052260445390708926784305550254164144478760386799808902334238705589797484812261432664845767910173850707751023171762337994040031144903432152102783689570240112748749737951232 rfl
  have hInt13 : (4566316090919456334140031990768394354590174151562587066079569796111711853798995470135050585612001943328009237169165176567031894247026459328502277038569033380329807890520999307 : Int) * 1099511627776 < ((1702516692573 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1860945338208243501768098292321729912087494058893397259943162954812217139696159045061673180408496881326526062707347105634209786391043247169591567721579268159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P05AtanPositive.lo) = N3.frac (1702516692573) 1099511627776 := root129_rdn_cert (1702516692573 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702516692575 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1088052276832925412117231599881553556974605898964228414234562044307747575532088165184733593397686931803514465760586501297736690274974131278762772166951298745878453218101428223 rfl
  have hInt17 : (4566316090922138431846452935322628410832780539048109802865591961503715047826997764420473787275660205199947925272283906534266519181427337226240902889228801510072878354863749749 : Int) * 1099511627776 ≤ (1702516692575 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1860945321820708798577650997990430519257366920315968654610935149210059361648883141309604432778720123373719347969932366674467136147214019322980898338317539654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G019082P05AtanPositive.hi) = N3.frac (1702516692575) 1099511627776 := root129_rup_cert (1702516692575 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P05AtanValue.lo = N3.frac (1702516692573) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G019082P05AtanValue.hi = N3.frac (1702516692575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702516692573 : Int) * 1099511627776 = (1702516692573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P05AtanPositive.lo) = q11EdgeS000G019082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702516692575 : Int) * 1099511627776 = (1702516692575 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P05AtanPositive.hi) = q11EdgeS000G019082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P05 : EV := ⟨⟨((-56733375467 : Rat) / 68719476736), ((-453867003735 : Rat) / 549755813888)⟩, ⟨((468456840979 : Rat) / 1099511627776), ((117114210245 : Rat) / 274877906944)⟩, ⟨((1702516692573 : Rat) / 1099511627776), ((1702516692575 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G019082P05AtU_exact : edge q11EdgeS000G019082P05U q11EdgeS000G019082Y = q11EdgeS000G019082P05 := by
  refine q11Edge082_exact q11EdgeS000G019082P05U q11EdgeS000G019082Y q11EdgeS000G019082P05LogArgument q11EdgeS000G019082P05AtanArgument q11EdgeS000G019082P05LogValue q11EdgeS000G019082P05AtanValue q11EdgeS000G019082P05
    q11EdgeS000G019082P05LogArgument_exact q11EdgeS000G019082P05AtanArgument_exact q11EdgeS000G019082P05LogValue_exact q11EdgeS000G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P05U = N3.frac (239245412107247650213) (156284956976933622500) := rfl
  have hBridge5 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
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
  have hInt17 : 0 < (156284956976933622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156284956976933622499 rfl
  have hInt18 : (0 : Int) * 156284956976933622500 ≤ (239245412107247650213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239245412107247650213 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P05LogValue.lo = N3.frac (468456840979) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G019082P05LogValue.hi = N3.frac (117114210245) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468456840979 : Int) * (1099511627776 : Int) = (468456840979 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) = N3.frac (468456840979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117114210245 : Int) * (274877906944 : Int) = (117114210245 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) = N3.frac (117114210245) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P05AtanValue.lo = N3.frac (1702516692573) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G019082P05AtanValue.hi = N3.frac (1702516692575) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468456840979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631054786797 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631054786797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239245412107247650213 : Int) * (-631054786797 : Int) * (171837127442610415360079298560000 : Int) = (-150976962529499568403643946637761 : Int) * 156284956976933622500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (-150976962529499568403643946637761) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (1702516692573 : Int) * (2147964093032630192000991232 : Int) = (113897402816065647146015625 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.lo) = N3.frac (113897402816065647146015625) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-150976962529499568403643946637761 : Int) * 2147964093032630192000991232 + (113897402816065647146015625 : Int) * 171837127442610415360079298560000) * (171837127442610415360079298560000 : Int) = (-141865170304214316631962696637761 : Int) * 171837127442610415360079298560000 * 2147964093032630192000991232 := rfl
  have hBridge57 : ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.lo)) = N3.frac (-141865170304214316631962696637761) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117114210245 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157763696699 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157763696699) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239245412107247650213 : Int) * (-157763696699 : Int) * (42959281860652603840019824640000 : Int) = (-37744240632315080747884174746887 : Int) * 156284956976933622500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (-37744240632315080747884174746887) (42959281860652603840019824640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (1702516692575 : Int) * (2147964093032630192000991232 : Int) = (113897402816199446013671875 : Int) * 62513982790773449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.hi) = N3.frac (113897402816199446013671875) (2147964093032630192000991232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42959281860652603840019824640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147964093032630192000991232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34067630341516735797002240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37744240632315080747884174746887 : Int) * 2147964093032630192000991232 + (113897402816199446013671875 : Int) * 42959281860652603840019824640000) * (34067630341516735797002240000 : Int) = (-28125529402054791298660378467 : Int) * 42959281860652603840019824640000 * 2147964093032630192000991232 := rfl
  have hBridge77 : ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.hi)) = N3.frac (-28125529402054791298660378467) (34067630341516735797002240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171837127442610415360079298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-907734007472 : Int) * 171837127442610415360079298560000 ≤ (-141865170304214316631962696637761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51398634878471079680479502270464 rfl
  have hInt80 : (-141865170304214316631962696637761 : Int) * 1099511627776 < ((-907734007472 : Int)+1) * 171837127442610415360079298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120438492564139335679599796289535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.lo))) = N3.frac (-907734007472) 1099511627776 := root129_rdn_cert (-907734007472 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34067630341516735797002240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-907734007470 : Int)-1) * 34067630341516735797002240000 < (-28125529402054791298660378467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30607393497530767116345540607 rfl
  have hInt84 : (-28125529402054791298660378467 : Int) * 1099511627776 ≤ (-907734007470 : Int) * 34067630341516735797002240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3460236843985968680656699392 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.hi))) = N3.frac (-907734007470) 1099511627776 := root129_rup_cert (-907734007470 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P05.g.lo = N3.frac (-56733375467) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-907734007472 : Int) * 68719476736 = (-56733375467 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.lo))) = q11EdgeS000G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P05.g.hi = N3.frac (-453867003735) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-907734007470 : Int) * 549755813888 = (-453867003735 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P05AtanValue.hi))) = q11EdgeS000G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P05.l.lo = N3.frac (468456840979) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468456840979 : Int) * 1099511627776 = (468456840979 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.lo) = q11EdgeS000G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P05.l.hi = N3.frac (117114210245) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117114210245 : Int) * 274877906944 = (117114210245 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P05LogValue.hi) = q11EdgeS000G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P05.a.lo = N3.frac (1702516692573) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702516692573 : Int) * 1099511627776 = (1702516692573 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G019082P05AtanValue.lo = q11EdgeS000G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P05.a.hi = N3.frac (1702516692575) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702516692575 : Int) * 1099511627776 = (1702516692575 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G019082P05AtanValue.hi = q11EdgeS000G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P05_exact : edge (q11EdgeS000G019082X - pinnedEdge 5) q11EdgeS000G019082Y = q11EdgeS000G019082P05 := by
  rw [q11EdgeS000G019082P05U_exact]
  exact q11EdgeS000G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
