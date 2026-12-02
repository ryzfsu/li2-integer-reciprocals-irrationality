/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082P05U : Rat := ((238851127133159438677 : Rat) / 156669550201756302500)
def q11EdgeS001G027082P05LogArgument : Rat := ((57393636434816665818273176566773723510329 : Rat) / 24545347960420638285383355598471506250000)
def q11EdgeS001G027082P05AtanArgument : Rat := ((18373163625627649129 : Rat) / 1426244918750000000)
theorem q11EdgeS001G027082P05U_exact : q11EdgeS001G027082X - pinnedEdge 5 = q11EdgeS001G027082P05U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (28 : Int) * 313339100403512605000) * (156669550201756302500 : Int) = (238851127133159438677 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 5) = N3.frac (238851127133159438677) (156669550201756302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P05U = N3.frac (238851127133159438677) (156669550201756302500) := rfl
  have hInt9 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238851127133159438677 : Int) * 156669550201756302500 = (238851127133159438677 : Int) * 156669550201756302500 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 5) = q11EdgeS001G027082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P05LogArgument_exact : q11EdgeS001G027082P05U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P05LogArgument := by
  have hBridge1 : q11EdgeS001G027082P05U = N3.frac (238851127133159438677) (156669550201756302500) := rfl
  have hInt2 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238851127133159438677 : Int) * (238851127133159438677 : Int) * (24545347960420638285383355598471506250000 : Int) = (57049860932780693015109114066773723510329 : Int) * 156669550201756302500 * 156669550201756302500 := rfl
  have hBridge6 : (q11EdgeS001G027082P05U * q11EdgeS001G027082P05U) = N3.frac (57049860932780693015109114066773723510329) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05U ^ 2) = (q11EdgeS001G027082P05U * q11EdgeS001G027082P05U) := pow_two q11EdgeS001G027082P05U
  have hBridge8 : (q11EdgeS001G027082P05U ^ 2) = N3.frac (57049860932780693015109114066773723510329) (24545347960420638285383355598471506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57049860932780693015109114066773723510329 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 24545347960420638285383355598471506250000) * (24545347960420638285383355598471506250000 : Int) = (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P05U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P05LogArgument = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := rfl
  have hInt23 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 = (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 := rfl
  have hBridge26 : ((q11EdgeS001G027082P05U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P05AtanArgument_exact : q11EdgeS001G027082P05U / q11EdgeS001G027082Y = q11EdgeS001G027082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P05U = N3.frac (238851127133159438677) (156669550201756302500) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238851127133159438677 : Int) * 62667820080702521 * (1426244918750000000 : Int) = (18373163625627649129 : Int) * 156669550201756302500 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P05U / q11EdgeS001G027082Y) = N3.frac (18373163625627649129) (1426244918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P05AtanArgument = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hInt10 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18373163625627649129 : Int) * 1426244918750000000 = (18373163625627649129 : Int) * 1426244918750000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P05U / q11EdgeS001G027082Y) = q11EdgeS001G027082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P05LogK : Int := 1
def q11EdgeS001G027082P05LogDown : Rat := ((1285477205745 : Rat) / 1099511627776)
def q11EdgeS001G027082P05LogUp : Rat := ((642738602873 : Rat) / 549755813888)
def q11EdgeS001G027082P05LogY : Rat := ((185965577969 : Rat) / 2384988833521)
theorem q11EdgeS001G027082P05LogK_exact : logRed q11EdgeS001G027082P05LogArgument = q11EdgeS001G027082P05LogK := by
  have hBridge1 : q11EdgeS001G027082P05LogArgument = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := rfl
  have hInt2 : (24545347960420638285383355598471506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7224907036950447929539011490083358083769 : Int) * 57393636434816665818273176566773723510329 + (-16893779156145088800802761224406689317603 : Int) * 24545347960420638285383355598471506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P05LogArgument.num = (57393636434816665818273176566773723510329 : Int) ∧ q11EdgeS001G027082P05LogArgument.den = (24545347960420638285383355598471506250000 : Nat) := N3.canonical hInt2 (7224907036950447929539011490083358083769) (-16893779156145088800802761224406689317603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57393636434816665818273176566773723510329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57393636434816665818273176566773723510329 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57393636434816665818273176566773723510329 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24545347960420638285383355598471506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24545347960420638285383355598471506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24545347960420638285383355598471506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49090695920841276570766711196943012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57393636434816665818273176566773723510329 : Int) * 1 * (49090695920841276570766711196943012500000 : Int) = (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P05LogArgument / pow2z (1 : Int)) = N3.frac (57393636434816665818273176566773723510329) (49090695920841276570766711196943012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49090695920841276570766711196943012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49090695920841276570766711196943012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57393636434816665818273176566773723510329 : Int) * 3 ≤ (4 : Int) * 49090695920841276570766711196943012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24181874378915108828247315087450879469013 rfl
  have hBridge42 : (q11EdgeS001G027082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49090695920841276570766711196943012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49090695920841276570766711196943012499999 rfl
  have hInt45 : (2 : Int) * 49090695920841276570766711196943012500000 ≤ (57393636434816665818273176566773723510329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73999517462767444313286107306435145530987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G027082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57393636434816665818273176566773723510329 : Int) - (Nat.log2 24545347960420638285383355598471506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G027082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G027082P05LogDown_exact : rdn (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK) = q11EdgeS001G027082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogArgument = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := rfl
  have hInt10 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49090695920841276570766711196943012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57393636434816665818273176566773723510329 : Int) * 1 * (49090695920841276570766711196943012500000 : Int) = (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK) = N3.frac (57393636434816665818273176566773723510329) (49090695920841276570766711196943012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49090695920841276570766711196943012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285477205745 : Int) * 49090695920841276570766711196943012500000 ≤ (57393636434816665818273176566773723510329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28699638134631710661927799003792726798304 rfl
  have hInt18 : (57393636434816665818273176566773723510329 : Int) * 1099511627776 < ((1285477205745 : Int)+1) * 49090695920841276570766711196943012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20391057786209565908838912193150285701695 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK)) = N3.frac (1285477205745) 1099511627776 := root129_rdn_cert (1285477205745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P05LogDown = N3.frac (1285477205745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285477205745 : Int) * 1099511627776 = (1285477205745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK)) = q11EdgeS001G027082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P05LogUp_exact : rup (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK) = q11EdgeS001G027082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G027082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogArgument = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := rfl
  have hInt10 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49090695920841276570766711196943012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57393636434816665818273176566773723510329 : Int) * 1 * (49090695920841276570766711196943012500000 : Int) = (57393636434816665818273176566773723510329 : Int) * 24545347960420638285383355598471506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK) = N3.frac (57393636434816665818273176566773723510329) (49090695920841276570766711196943012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49090695920841276570766711196943012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285477205746 : Int)-1) * 49090695920841276570766711196943012500000 < (57393636434816665818273176566773723510329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28699638134631710661927799003792726798303 rfl
  have hInt18 : (57393636434816665818273176566773723510329 : Int) * 1099511627776 ≤ (1285477205746 : Int) * 49090695920841276570766711196943012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20391057786209565908838912193150285701696 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK)) = N3.frac (1285477205746) 1099511627776 := root129_rup_cert (1285477205746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P05LogUp = N3.frac (642738602873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285477205746 : Int) * 549755813888 = (642738602873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P05LogArgument / pow2z q11EdgeS001G027082P05LogK)) = q11EdgeS001G027082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P05LogY_exact : logCoordinate q11EdgeS001G027082P05LogDown = q11EdgeS001G027082P05LogY := by
  have hBridge1 : q11EdgeS001G027082P05LogDown = N3.frac (1285477205745) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285477205745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185965577969 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P05LogDown - (1 : Rat)) = N3.frac (185965577969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285477205745 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2384988833521 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P05LogDown + (1 : Rat)) = N3.frac (2384988833521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185965577969 : Int) * 1099511627776 * (2384988833521 : Int) = (185965577969 : Int) * 1099511627776 * (2384988833521 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P05LogDown - (1 : Rat)) / (q11EdgeS001G027082P05LogDown + (1 : Rat))) = N3.frac (185965577969) (2384988833521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P05LogDown = ((q11EdgeS001G027082P05LogDown - (1 : Rat)) / (q11EdgeS001G027082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P05LogDown = N3.frac (185965577969) (2384988833521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt23 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185965577969 : Int) * 2384988833521 = (185965577969 : Int) * 2384988833521 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P05LogDown = q11EdgeS001G027082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P05LogH0 : Rat := ((2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404 : Rat) / 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495)
def q11EdgeS001G027082P05LogH1 : Rat := ((173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669 : Rat) / 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695)
def q11EdgeS001G027082P05LogH2 : Rat := ((18299708248697641935899702340378112407028652156736569185458330933706962741664 : Rat) / 91101032490036319414036391443749845694770668450640649813273148385053625474895)
def q11EdgeS001G027082P05LogH3 : Rat := ((459770983891154338039761096646872229683520822725017 : Rat) / 3203174472147063885091297058458025567889290764979619)
def q11EdgeS001G027082P05LogH4 : Rat := ((62881137861922560749316500 : Rat) / 563129001865966165072486659)
def q11EdgeS001G027082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P05LogP1 : Rat := ((34583196189344218164961 : Rat) / 5688171736019860253257441)
def q11EdgeS001G027082P05LogP2 : Rat := ((1195997458670672452382446143212347118208131521 : Rat) / 32355297698455190758497950085434601695851421868481)
def q11EdgeS001G027082P05LogP3 : Rat := ((41361414755164968611821533740425970340145552456645333051627161835681 : Rat) / 184042489878861251341487659482322920595496299900284141036915451282936617121)
def q11EdgeS001G027082P05LogP4 : Rat := ((1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441 : Rat) / 1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361)
def q11EdgeS001G027082P05LogP5 : Rat := ((49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801 : Rat) / 5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201)
def q11EdgeS001G027082P05LogP6 : Rat := ((1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761 : Rat) / 33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641)
theorem q11EdgeS001G027082P05LogH6_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 6 0 = q11EdgeS001G027082P05LogH6 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P05LogH5_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 5 1 = q11EdgeS001G027082P05LogH5 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5688171736019860253257441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH6)) = q11EdgeS001G027082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 5 0 q11EdgeS001G027082P05LogH6 q11EdgeS001G027082P05LogH5 q11EdgeS001G027082P05LogH6_exact hBridge32
theorem q11EdgeS001G027082P05LogH4_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 4 2 = q11EdgeS001G027082P05LogH4 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH4 = N3.frac (62881137861922560749316500) (563129001865966165072486659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62569889096218462785831851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (1 : Int) * (62569889096218462785831851 : Int) = (34583196189344218164961 : Int) * 5688171736019860253257441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH5) = N3.frac (34583196189344218164961) (62569889096218462785831851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62569889096218462785831851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563129001865966165072486659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62569889096218462785831851 + (34583196189344218164961 : Int) * 9) * (563129001865966165072486659 : Int) = (62881137861922560749316500 : Int) * 9 * 62569889096218462785831851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH5)) = N3.frac (62881137861922560749316500) (563129001865966165072486659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563129001865966165072486659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563129001865966165072486659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62881137861922560749316500 : Int) * 563129001865966165072486659 = (62881137861922560749316500 : Int) * 563129001865966165072486659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH5)) = q11EdgeS001G027082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 4 1 q11EdgeS001G027082P05LogH5 q11EdgeS001G027082P05LogH4 q11EdgeS001G027082P05LogH5_exact hBridge32
theorem q11EdgeS001G027082P05LogH3_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 3 3 = q11EdgeS001G027082P05LogH3 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH3 = N3.frac (459770983891154338039761096646872229683520822725017) (3203174472147063885091297058458025567889290764979619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH4 = N3.frac (62881137861922560749316500) (563129001865966165072486659) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563129001865966165072486659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (62881137861922560749316500 : Int) * (3203174472147063885091297058458025567889290764979619 : Int) = (2174630727288068741004374010011434270764999156500 : Int) * 5688171736019860253257441 * 563129001865966165072486659 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH4) = N3.frac (2174630727288068741004374010011434270764999156500) (3203174472147063885091297058458025567889290764979619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3203174472147063885091297058458025567889290764979619 + (2174630727288068741004374010011434270764999156500 : Int) * 7) * (3203174472147063885091297058458025567889290764979619 : Int) = (459770983891154338039761096646872229683520822725017 : Int) * 7 * 3203174472147063885091297058458025567889290764979619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH4)) = N3.frac (459770983891154338039761096646872229683520822725017) (3203174472147063885091297058458025567889290764979619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (459770983891154338039761096646872229683520822725017 : Int) * 3203174472147063885091297058458025567889290764979619 = (459770983891154338039761096646872229683520822725017 : Int) * 3203174472147063885091297058458025567889290764979619 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH4)) = q11EdgeS001G027082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 3 2 q11EdgeS001G027082P05LogH4 q11EdgeS001G027082P05LogH3 q11EdgeS001G027082P05LogH4_exact hBridge32
theorem q11EdgeS001G027082P05LogH2_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 2 4 = q11EdgeS001G027082P05LogH2 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH2 = N3.frac (18299708248697641935899702340378112407028652156736569185458330933706962741664) (91101032490036319414036391443749845694770668450640649813273148385053625474895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH3 = N3.frac (459770983891154338039761096646872229683520822725017) (3203174472147063885091297058458025567889290764979619) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3203174472147063885091297058458025567889290764979619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18220206498007263882807278288749969138954133690128129962654629677010725094979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (459770983891154338039761096646872229683520822725017 : Int) * (18220206498007263882807278288749969138954133690128129962654629677010725094979 : Int) = (15900350138075610618484810325628653614903693321687844560740251339247529337 : Int) * 5688171736019860253257441 * 3203174472147063885091297058458025567889290764979619 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH3) = N3.frac (15900350138075610618484810325628653614903693321687844560740251339247529337) (18220206498007263882807278288749969138954133690128129962654629677010725094979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18220206498007263882807278288749969138954133690128129962654629677010725094979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91101032490036319414036391443749845694770668450640649813273148385053625474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18220206498007263882807278288749969138954133690128129962654629677010725094979 + (15900350138075610618484810325628653614903693321687844560740251339247529337 : Int) * 5) * (91101032490036319414036391443749845694770668450640649813273148385053625474895 : Int) = (18299708248697641935899702340378112407028652156736569185458330933706962741664 : Int) * 5 * 18220206498007263882807278288749969138954133690128129962654629677010725094979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH3)) = N3.frac (18299708248697641935899702340378112407028652156736569185458330933706962741664) (91101032490036319414036391443749845694770668450640649813273148385053625474895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91101032490036319414036391443749845694770668450640649813273148385053625474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91101032490036319414036391443749845694770668450640649813273148385053625474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18299708248697641935899702340378112407028652156736569185458330933706962741664 : Int) * 91101032490036319414036391443749845694770668450640649813273148385053625474895 = (18299708248697641935899702340378112407028652156736569185458330933706962741664 : Int) * 91101032490036319414036391443749845694770668450640649813273148385053625474895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH3)) = q11EdgeS001G027082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 2 3 q11EdgeS001G027082P05LogH3 q11EdgeS001G027082P05LogH2 q11EdgeS001G027082P05LogH3_exact hBridge32
theorem q11EdgeS001G027082P05LogH1_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 1 5 = q11EdgeS001G027082P05LogH1 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH1 = N3.frac (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669) (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH2 = N3.frac (18299708248697641935899702340378112407028652156736569185458330933706962741664) (91101032490036319414036391443749845694770668450640649813273148385053625474895) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91101032490036319414036391443749845694770668450640649813273148385053625474895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (18299708248697641935899702340378112407028652156736569185458330933706962741664 : Int) * (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) = (632862400572471246803581545589301952941917970948295139495418421364176730690009908774740379579635104 : Int) * 5688171736019860253257441 * 91101032490036319414036391443749845694770668450640649813273148385053625474895 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH2) = N3.frac (632862400572471246803581545589301952941917970948295139495418421364176730690009908774740379579635104) (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 + (632862400572471246803581545589301952941917970948295139495418421364176730690009908774740379579635104 : Int) * 3) * (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) = (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669 : Int) * 3 * 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH2)) = N3.frac (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669) (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669 : Int) * 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 = (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669 : Int) * 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH2)) = q11EdgeS001G027082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 1 4 q11EdgeS001G027082P05LogH2 q11EdgeS001G027082P05LogH1 q11EdgeS001G027082P05LogH2_exact hBridge32
theorem q11EdgeS001G027082P05LogH0_exact : hsum (q11EdgeS001G027082P05LogY ^ 2) 0 6 = q11EdgeS001G027082P05LogH0 := by
  have hBridge1 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt2 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge6 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge8 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P05LogH0 = N3.frac (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404) (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P05LogH1 = N3.frac (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669) (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695) := rfl
  have hInt19 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34583196189344218164961 : Int) * (173365635111256332340689036770185675528576801016495150352312184176555331492103301769313157127685449669 : Int) * (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) = (5995537771542840184391929511858369260873631753013161279962918335298943135885994326387120585323011828871557454495283304847909 : Int) * 5688171736019860253257441 * 518198318132051583281656365673789120726904649136640565638450297265573464284239875581615250244317443695 := rfl
  have hBridge23 : ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH1) = N3.frac (5995537771542840184391929511858369260873631753013161279962918335298943135885994326387120585323011828871557454495283304847909) (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 + (5995537771542840184391929511858369260873631753013161279962918335298943135885994326387120585323011828871557454495283304847909 : Int) * 1) * (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) = (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404 : Int) * 1 * 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH1)) = N3.frac (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404) (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404 : Int) * 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 = (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404 : Int) * 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P05LogY ^ 2) * q11EdgeS001G027082P05LogH1)) = q11EdgeS001G027082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 0 5 q11EdgeS001G027082P05LogH1 q11EdgeS001G027082P05LogH0 q11EdgeS001G027082P05LogH1_exact hBridge32
theorem q11EdgeS001G027082P05LogP0_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P05LogP0 := by
  have hBridge1 : q11EdgeS001G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P05LogP1_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P05LogP1 := by
  have hBridge1 : q11EdgeS001G027082P05LogP1 = N3.frac (34583196189344218164961) (5688171736019860253257441) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34583196189344218164961 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 1 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP0 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34583196189344218164961 : Int) * 5688171736019860253257441 = (34583196189344218164961 : Int) * 5688171736019860253257441 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP0 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 0 q11EdgeS001G027082P05LogP0 q11EdgeS001G027082P05LogP1 q11EdgeS001G027082P05LogP0_exact hBridge19
theorem q11EdgeS001G027082P05LogP2_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P05LogP2 := by
  have hBridge1 : q11EdgeS001G027082P05LogP2 = N3.frac (1195997458670672452382446143212347118208131521) (32355297698455190758497950085434601695851421868481) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP1 = N3.frac (34583196189344218164961) (5688171736019860253257441) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32355297698455190758497950085434601695851421868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34583196189344218164961 : Int) * (34583196189344218164961 : Int) * (32355297698455190758497950085434601695851421868481 : Int) = (1195997458670672452382446143212347118208131521 : Int) * 5688171736019860253257441 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP1 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (1195997458670672452382446143212347118208131521) (32355297698455190758497950085434601695851421868481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32355297698455190758497950085434601695851421868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32355297698455190758497950085434601695851421868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1195997458670672452382446143212347118208131521 : Int) * 32355297698455190758497950085434601695851421868481 = (1195997458670672452382446143212347118208131521 : Int) * 32355297698455190758497950085434601695851421868481 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP1 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 1 q11EdgeS001G027082P05LogP1 q11EdgeS001G027082P05LogP2 q11EdgeS001G027082P05LogP1_exact hBridge19
theorem q11EdgeS001G027082P05LogP3_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P05LogP3 := by
  have hBridge1 : q11EdgeS001G027082P05LogP3 = N3.frac (41361414755164968611821533740425970340145552456645333051627161835681) (184042489878861251341487659482322920595496299900284141036915451282936617121) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP2 = N3.frac (1195997458670672452382446143212347118208131521) (32355297698455190758497950085434601695851421868481) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (32355297698455190758497950085434601695851421868481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184042489878861251341487659482322920595496299900284141036915451282936617121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195997458670672452382446143212347118208131521 : Int) * (34583196189344218164961 : Int) * (184042489878861251341487659482322920595496299900284141036915451282936617121 : Int) = (41361414755164968611821533740425970340145552456645333051627161835681 : Int) * 32355297698455190758497950085434601695851421868481 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP2 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (41361414755164968611821533740425970340145552456645333051627161835681) (184042489878861251341487659482322920595496299900284141036915451282936617121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184042489878861251341487659482322920595496299900284141036915451282936617121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184042489878861251341487659482322920595496299900284141036915451282936617121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41361414755164968611821533740425970340145552456645333051627161835681 : Int) * 184042489878861251341487659482322920595496299900284141036915451282936617121 = (41361414755164968611821533740425970340145552456645333051627161835681 : Int) * 184042489878861251341487659482322920595496299900284141036915451282936617121 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP2 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 2 q11EdgeS001G027082P05LogP2 q11EdgeS001G027082P05LogP3 q11EdgeS001G027082P05LogP2_exact hBridge19
theorem q11EdgeS001G027082P05LogP4_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P05LogP4 := by
  have hBridge1 : q11EdgeS001G027082P05LogP4 = N3.frac (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441) (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP3 = N3.frac (41361414755164968611821533740425970340145552456645333051627161835681) (184042489878861251341487659482322920595496299900284141036915451282936617121) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (184042489878861251341487659482322920595496299900284141036915451282936617121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41361414755164968611821533740425970340145552456645333051627161835681 : Int) * (34583196189344218164961 : Int) * (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 : Int) = (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441 : Int) * 184042489878861251341487659482322920595496299900284141036915451282936617121 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP3 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441) (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441 : Int) * 1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 = (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441 : Int) * 1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP3 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 3 q11EdgeS001G027082P05LogP3 q11EdgeS001G027082P05LogP4 q11EdgeS001G027082P05LogP3_exact hBridge19
theorem q11EdgeS001G027082P05LogP5_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P05LogP5 := by
  have hBridge1 : q11EdgeS001G027082P05LogP5 = N3.frac (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801) (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP4 = N3.frac (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441) (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1430409921146706860849864800592426704579702677436909184771940225497645187341931686033773441 : Int) * (34583196189344218164961 : Int) * (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 : Int) = (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801 : Int) * 1046865289155659764205366395300584082276575048760890031592828883364794877341898738548717677261247361 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP4 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801) (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801 : Int) * 5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 = (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801 : Int) * 5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP4 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 4 q11EdgeS001G027082P05LogP4 q11EdgeS001G027082P05LogP5 q11EdgeS001G027082P05LogP4_exact hBridge19
theorem q11EdgeS001G027082P05LogP6_exact : (q11EdgeS001G027082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P05LogP6 := by
  have hBridge1 : q11EdgeS001G027082P05LogP6 = N3.frac (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761) (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641) := rfl
  have hBridge2 : q11EdgeS001G027082P05LogP5 = N3.frac (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801) (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201) := rfl
  have hBridge3 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hInt4 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge8 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge10 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge9.trans hBridge8
  have hInt11 : (5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49468146934200956298242325817523185386667473787013531717138371418999767421062062893755050980296182635131438600801 : Int) * (34583196189344218164961 : Int) * (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 : Int) = (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761 : Int) * 5954749549195482184954445235477546727022274068338879763077718684300730663966396991306299785306731265991489843236855114863201 * 5688171736019860253257441 := rfl
  have hBridge15 : (q11EdgeS001G027082P05LogP5 * (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761) (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761 : Int) * 33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 = (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761 : Int) * 33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 := rfl
  have hBridge19 : (q11EdgeS001G027082P05LogP5 * (q11EdgeS001G027082P05LogY ^ 2)) = q11EdgeS001G027082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05LogY ^ 2) 5 q11EdgeS001G027082P05LogP5 q11EdgeS001G027082P05LogP6 q11EdgeS001G027082P05LogP5_exact hBridge19
def q11EdgeS001G027082P05LogPositive : QI := ⟨((933937370037 : Rat) / 1099511627776), ((933937370039 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P05LogPositive_exact : logPos q11EdgeS001G027082P05LogArgument q11EdgeS001G027082P05LogK = q11EdgeS001G027082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P05LogArgument q11EdgeS001G027082P05LogK q11EdgeS001G027082P05LogDown q11EdgeS001G027082P05LogUp q11EdgeS001G027082P05LogY q11EdgeS001G027082P05LogH0 q11EdgeS001G027082P05LogP6 q11EdgeS001G027082P05LogPositive
    q11EdgeS001G027082P05LogDown_exact q11EdgeS001G027082P05LogUp_exact q11EdgeS001G027082P05LogY_exact q11EdgeS001G027082P05LogH0_exact q11EdgeS001G027082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05LogDown = N3.frac (1285477205745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G027082P05LogUp = N3.frac (642738602873) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G027082P05LogY = N3.frac (185965577969) (2384988833521) := rfl
  have hBridge7 : q11EdgeS001G027082P05LogH0 = N3.frac (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404) (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495) := rfl
  have hBridge8 : q11EdgeS001G027082P05LogP6 = N3.frac (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761) (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285477205745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285477205744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2384988833521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384988833520 rfl
  have hInt15 : (0 : Int) * 2384988833521 ≤ (185965577969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185965577969 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G027082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185965577969 : Int) * (2953596564623306521736842321073243999136899295580758644003433667064160621799252505023005514312154988494659029856738565162132404 : Int) * (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) = (549267292227426056082638943959405288681254414657224748747591257916139749438748412788774296110534003917315811756893214539707720702363407476 : Int) * 2384988833521 * 2947601026851763681552450391561385629876025663827745482723470748728861678663366510696618393726831976665787472402243281857284495 := rfl
  have hBridge21 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0) = N3.frac (549267292227426056082638943959405288681254414657224748747591257916139749438748412788774296110534003917315811756893214539707720702363407476) (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (549267292227426056082638943959405288681254414657224748747591257916139749438748412788774296110534003917315811756893214539707720702363407476 : Int) * (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) = (1098534584454852112165277887918810577362508829314449497495182515832279498877496825577548592221068007834631623513786429079415441404726814952 : Int) * 1 * 7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) = N3.frac (1098534584454852112165277887918810577362508829314449497495182515832279498877496825577548592221068007834631623513786429079415441404726814952) (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80783478595798304564392597035264042639821476886104377964721030457478403786030885596598782079915472708178220998991696373402244898040366733590983252156722587174961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185965577969 : Int) * (1710766630548778380375241320798856463105947575893173856833641719683368420391928041391551765672261190553588101088246892753596761644733761 : Int) * (80783478595798304564392597035264042639821476886104377964721030457478403786030885596598782079915472708178220998991696373402244898040366733590983252156722587174961 : Int) = (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 2384988833521 * 33871638080810746137481054737347867960295492787655507744824946491657056183741703634580227188132571999829213031405701505873622852925202449875350328641 := rfl
  have hBridge31 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) = N3.frac (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409) (80783478595798304564392597035264042639821476886104377964721030457478403786030885596598782079915472708178220998991696373402244898040366733590983252156722587174961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2384988833521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185965577969 : Int) * (185965577969 : Int) * (5688171736019860253257441 : Int) = (34583196189344218164961 : Int) * 2384988833521 * 2384988833521 := rfl
  have hBridge36 : (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) = N3.frac (34583196189344218164961) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G027082P05LogY ^ 2) = (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogY) := pow_two q11EdgeS001G027082P05LogY
  have hBridge38 : (q11EdgeS001G027082P05LogY ^ 2) = N3.frac (34583196189344218164961) (5688171736019860253257441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5688171736019860253257441 - (34583196189344218164961 : Int) * 1) * (5688171736019860253257441 : Int) = (5653588539830516035092480 : Int) * 1 * 5688171736019860253257441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2)) = N3.frac (5653588539830516035092480) (5688171736019860253257441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80783478595798304564392597035264042639821476886104377964721030457478403786030885596598782079915472708178220998991696373402244898040366733590983252156722587174961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5688171736019860253257441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80292327656834033504530575508169199041080004098049266656095602159090264771723874898231489290781510286485531756154112772931151875630340448569561564312441538478080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5653588539830516035092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 5688171736019860253257441 * (80292327656834033504530575508169199041080004098049266656095602159090264771723874898231489290781510286485531756154112772931151875630340448569561564312441538478080 : Int) = (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 80783478595798304564392597035264042639821476886104377964721030457478403786030885596598782079915472708178220998991696373402244898040366733590983252156722587174961 * (5653588539830516035092480 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))) = N3.frac (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409) (80292327656834033504530575508169199041080004098049266656095602159090264771723874898231489290781510286485531756154112772931151875630340448569561564312441538478080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80292327656834033504530575508169199041080004098049266656095602159090264771723874898231489290781510286485531756154112772931151875630340448569561564312441538478080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * (40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 : Int) = (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 1 * 80292327656834033504530575508169199041080004098049266656095602159090264771723874898231489290781510286485531756154112772931151875630340448569561564312441538478080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2)))) = N3.frac (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409) (40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G027082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G027082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G027082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G027082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642738602873 : Int) * 1099511627776 - (1285477205745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285477205745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285477205745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285477205745 : Int) = (1 : Int) * 1099511627776 * (1285477205745 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) / q11EdgeS001G027082P05LogDown) = N3.frac (1) (1285477205745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1098534584454852112165277887918810577362508829314449497495182515832279498877496825577548592221068007834631623513786429079415441404726814952 : Int) * 40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 - (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895) * (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) = (41404416915207433930018657003497725216164504128135039252820747972953280899499508285151669340449835666638498925761375487694707234285455405621386122751749959843107 : Int) * 7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 * 40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) = N3.frac (41404416915207433930018657003497725216164504128135039252820747972953280899499508285151669340449835666638498925761375487694707234285455405621386122751749959843107) (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G027082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41404416915207433930018657003497725216164504128135039252820747972953280899499508285151669340449835666638498925761375487694707234285455405621386122751749959843107 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664) * (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Int) = (107318848935974060982482405618665428423511381896347090554869970086432104633979077156147402692956871768867150397791733980011284310552842229296928371091123091818422211457617595519 : Int) * 264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogK : Rat) * L2.lo)) = N3.frac (107318848935974060982482405618665428423511381896347090554869970086432104633979077156147402692956871768867150397791733980011284310552842229296928371091123091818422211457617595519) (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1098534584454852112165277887918810577362508829314449497495182515832279498877496825577548592221068007834631623513786429079415441404726814952 : Int) * 40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 + (318143705220082263153373479320210282955768665832388567687869042683988691974947463719638079137024506132426054285637031283890979682829644909492111409 : Int) * 7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895) * (1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320 : Int) = (207022084576058167134637810446856748730457654519350276996048677510233803854314684679428693234854674446415538246211617558056388215492013832765997370322776278568529 : Int) * 7029995534716489661847331165749208815264474295815994382715927559219412308501500428781223871973829699946899154673521184500463770126689556895 * 40146163828417016752265287754084599520540002049024633328047801079545132385861937449115744645390755143242765878077056386465575937815170224284780782156220769239040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) = N3.frac (207022084576058167134637810446856748730457654519350276996048677510233803854314684679428693234854674446415538246211617558056388215492013832765997370322776278568529) (1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285477205745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((207022084576058167134637810446856748730457654519350276996048677510233803854314684679428693234854674446415538246211617558056388215492013832765997370322776278568529 : Int) * 1285477205745 + (1 : Int) * 1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320) * (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) = (41404416915417755075824472464485121343244977523684870615448070310844522419674644526905967303498604367130025380427956278286445687776155420988370415836391032095453 : Int) * 1324823406337761552824754495884791784177820067617812899825577435624989368733443935820819573297894919727011273976542860753364005947900617401397765811155285384888320 * 1285477205745 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) / q11EdgeS001G027082P05LogDown)) = N3.frac (41404416915417755075824472464485121343244977523684870615448070310844522419674644526905967303498604367130025380427956278286445687776155420988370415836391032095453) (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G027082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((41404416915417755075824472464485121343244977523684870615448070310844522419674644526905967303498604367130025380427956278286445687776155420988370415836391032095453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664) * (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Int) = (107318848936074349920084820771336740964350302630145494161028649262483627890347834274791781277244256511439787178209252488224871455540906321703037749082904896729380288488863331201 : Int) * 264964681267552310564950899176958356835564013523562579965115487124997873746688787164163914659578983945402254795308572150672801189580123480279553162231057076977664 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) / q11EdgeS001G027082P05LogDown)) + ((q11EdgeS001G027082P05LogK : Rat) * L2.hi)) = N3.frac (107318848936074349920084820771336740964350302630145494161028649262483627890347834274791781277244256511439787178209252488224871455540906321703037749082904896729380288488863331201) (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933937370037 : Int) * 126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 ≤ (107318848935974060982482405618665428423511381896347090554869970086432104633979077156147402692956871768867150397791733980011284310552842229296928371091123091818422211457617595519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79394150573313748727240760511205236176510259839081917625418897203981166110087644923557981061721442587771953105085626896253088455167825978076192146493159559798800084034853535744 rfl
  have hInt114 : (107318848935974060982482405618665428423511381896347090554869970086432104633979077156147402692956871768867150397791733980011284310552842229296928371091123091818422211457617595519 : Int) * 1099511627776 < ((933937370037 : Int)+1) * 126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46950855066502683541355363745385777176629623928791169287268159873902494085591441363064979343427532758508266352211017386408731570075992057182841610826794872201199915965146464255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogK : Rat) * L2.lo))) = N3.frac (933937370037) 1099511627776 := root129_rdn_cert (933937370037 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933937370039 : Int)-1) * 126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 < (107318848936074349920084820771336740964350302630145494161028649262483627890347834274791781277244256511439787178209252488224871455540906321703037749082904896729380288488863331201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63317997964654495681207042730858435457089504508966590123296652180429804345076814318751835944599059594765389520317410279446138762381410585660040657439991144118596536809319038975 rfl
  have hInt118 : (107318848936074349920084820771336740964350302630145494161028649262483627890347834274791781277244256511439787178209252488224871455540906321703037749082904896729380288488863331201 : Int) * 1099511627776 ≤ (933937370039 : Int) * 126345005639816432268596124256591013353139883767873086912687057077883660195679086286622960405148975346280219457296644282661820025243818035259033757319954432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63027007675161936587389081525732577896050379258906496789390404897453855850602271967871124460549915751514829936979234003215681262862407449598993099879963287881403463190680961024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) / q11EdgeS001G027082P05LogDown)) + ((q11EdgeS001G027082P05LogK : Rat) * L2.hi))) = N3.frac (933937370039) 1099511627776 := root129_rup_cert (933937370039 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G027082P05LogPositive.lo = N3.frac (933937370037) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G027082P05LogPositive.hi = N3.frac (933937370039) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933937370037 : Int) * 1099511627776 = (933937370037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogK : Rat) * L2.lo))) = q11EdgeS001G027082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933937370039 : Int) * 1099511627776 = (933937370039 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G027082P05LogY * q11EdgeS001G027082P05LogP6) / ((1 : Rat) - (q11EdgeS001G027082P05LogY ^ 2))))) + ((q11EdgeS001G027082P05LogUp - q11EdgeS001G027082P05LogDown) / q11EdgeS001G027082P05LogDown)) + ((q11EdgeS001G027082P05LogK : Rat) * L2.hi))) = q11EdgeS001G027082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G027082P05LogValue : QI := ⟨((933937370037 : Rat) / 1099511627776), ((933937370039 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G027082P05LogValue_exact : logI q11EdgeS001G027082P05LogArgument = q11EdgeS001G027082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P05LogArgument q11EdgeS001G027082P05LogK q11EdgeS001G027082P05LogPositive q11EdgeS001G027082P05LogValue q11EdgeS001G027082P05LogK_exact q11EdgeS001G027082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05LogArgument = N3.frac (57393636434816665818273176566773723510329) (24545347960420638285383355598471506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24545347960420638285383355598471506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24545347960420638285383355598471506249999 rfl
  have hInt7 : (0 : Int) * 24545347960420638285383355598471506250000 < (57393636434816665818273176566773723510329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57393636434816665818273176566773723510328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P05LogPositive.lo = N3.frac (933937370037) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G027082P05LogPositive.hi = N3.frac (933937370039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G027082P05LogValue.lo = N3.frac (933937370037) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G027082P05LogValue.hi = N3.frac (933937370039) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (933937370037 : Int) * 1099511627776 = (933937370037 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G027082P05LogPositive.lo = q11EdgeS001G027082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (933937370039 : Int) * 1099511627776 = (933937370039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G027082P05LogPositive.hi = q11EdgeS001G027082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P05AtanMagnitude : Rat := ((18373163625627649129 : Rat) / 1426244918750000000)
def q11EdgeS001G027082P05AtanReduced : Rat := ((1426244918750000000 : Rat) / 18373163625627649129)
def q11EdgeS001G027082P05AtanRatio : Rat := ((1426244918750000000 : Rat) / 18373163625627649129)
def q11EdgeS001G027082P05AtanDown : Rat := ((21337817811 : Rat) / 274877906944)
def q11EdgeS001G027082P05AtanUp : Rat := ((85351271245 : Rat) / 1099511627776)
def q11EdgeS001G027082P05AtanIndex : Nat := 0
theorem q11EdgeS001G027082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P05AtanArgument = q11EdgeS001G027082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P05AtanArgument = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1426244918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426244918749999999 rfl
  have hInt5 : (0 : Int) * 1426244918750000000 ≤ (18373163625627649129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18373163625627649129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P05AtanMagnitude = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hInt8 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18373163625627649129 : Int) * 1426244918750000000 = (18373163625627649129 : Int) * 1426244918750000000 := rfl
  have hBridge11 : q11EdgeS001G027082P05AtanArgument = q11EdgeS001G027082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P05AtanMagnitude = q11EdgeS001G027082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P05AtanMagnitude = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1426244918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426244918749999999 rfl
  have hInt5 : (1 : Int) * 1426244918750000000 < (18373163625627649129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16946918706877649128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1426244918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1426244918750000000 * (18373163625627649129 : Int) = (1426244918750000000 : Int) * 1 * (18373163625627649129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P05AtanMagnitude) = N3.frac (1426244918750000000) (18373163625627649129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P05AtanReduced = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hInt14 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1426244918750000000 : Int) * 18373163625627649129 = (1426244918750000000 : Int) * 18373163625627649129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P05AtanMagnitude) = q11EdgeS001G027082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P05AtanIndex_exact : atIdx q11EdgeS001G027082P05AtanReduced = q11EdgeS001G027082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P05AtanReduced = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (18373163625627649129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18373163625627649128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1426244918750000000 : Int) * 8 < (1 : Int) * 18373163625627649129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6963204275627649128 rfl
  have hBridge13 : q11EdgeS001G027082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P05AtanIndex]
theorem q11EdgeS001G027082P05AtanRatio_exact : (q11EdgeS001G027082P05AtanReduced - (q11EdgeS001G027082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P05AtanReduced * ((q11EdgeS001G027082P05AtanIndex : Rat) / 4)) = q11EdgeS001G027082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P05AtanReduced = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1426244918750000000 : Int) * 1 - (0 : Int) * 18373163625627649129) * (18373163625627649129 : Int) = (1426244918750000000 : Int) * 18373163625627649129 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P05AtanReduced - ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1426244918750000000) (18373163625627649129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1426244918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18373163625627649129 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P05AtanReduced * ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P05AtanReduced * ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1426244918750000000 : Int) * 1 * (18373163625627649129 : Int) = (1426244918750000000 : Int) * 18373163625627649129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P05AtanReduced - ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P05AtanReduced * ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1426244918750000000) (18373163625627649129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P05AtanRatio = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hInt35 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18373163625627649129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1426244918750000000 : Int) * 18373163625627649129 = (1426244918750000000 : Int) * 18373163625627649129 := rfl
  have hBridge38 : ((q11EdgeS001G027082P05AtanReduced - ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P05AtanReduced * ((q11EdgeS001G027082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P05AtanDown_exact : rdn q11EdgeS001G027082P05AtanRatio = q11EdgeS001G027082P05AtanDown := by
  have hBridge1 : q11EdgeS001G027082P05AtanRatio = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hInt2 : 0 < (18373163625627649129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85351271244 : Int) * 18373163625627649129 ≤ (1426244918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721412644660653524 rfl
  have hInt4 : (1426244918750000000 : Int) * 1099511627776 < ((85351271244 : Int)+1) * 18373163625627649129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17651750980966995604 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P05AtanRatio) = N3.frac (85351271244) 1099511627776 := root129_rdn_cert (85351271244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85351271244 : Int) * 274877906944 = (21337817811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P05AtanRatio) = q11EdgeS001G027082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P05AtanUp_exact : rup q11EdgeS001G027082P05AtanRatio = q11EdgeS001G027082P05AtanUp := by
  have hBridge1 : q11EdgeS001G027082P05AtanRatio = N3.frac (1426244918750000000) (18373163625627649129) := rfl
  have hInt2 : 0 < (18373163625627649129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85351271245 : Int)-1) * 18373163625627649129 < (1426244918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721412644660653523 rfl
  have hInt4 : (1426244918750000000 : Int) * 1099511627776 ≤ (85351271245 : Int) * 18373163625627649129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17651750980966995605 rfl
  have hBridge5 : (rup q11EdgeS001G027082P05AtanRatio) = N3.frac (85351271245) 1099511627776 := root129_rup_cert (85351271245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P05AtanUp = N3.frac (85351271245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85351271245 : Int) * 1099511627776 = (85351271245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P05AtanRatio) = q11EdgeS001G027082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P05AtanH0 : Rat := ((946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G027082P05AtanH1 : Rat := ((12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G027082P05AtanH2 : Rat := ((33072358558493156991689613738629265022844504384249154980162350191269237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G027082P05AtanH3 : Rat := ((62506024080713548837348278373064772240999225975 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G027082P05AtanH4 : Rat := ((827038778764638698125007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G027082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P05AtanP1 : Rat := ((455302468935428831721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G027082P05AtanP2 : Rat := ((207300338218697136316883074070914935821841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G027082P05AtanP3 : Rat := ((94384355802122243104893322115544592124060881524982419625418361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G027082P05AtanP4 : Rat := ((42973430225586224604072310155964741923016691524869827611256312961083827866092629281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G027082P05AtanP5 : Rat := ((19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G027082P05AtanP6 : Rat := ((8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G027082P05AtanH6_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 6 0 = q11EdgeS001G027082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P05AtanH5_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 5 1 = q11EdgeS001G027082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-455302468935428831721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH6)) = q11EdgeS001G027082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 5 0 q11EdgeS001G027082P05AtanH6 q11EdgeS001G027082P05AtanH5 q11EdgeS001G027082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b9bb0f018fe55efe : q11EdgeS001G027082P05AtanH4 = N3.frac (827038778764638698125007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanH4_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 4 2 = q11EdgeS001G027082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH4 = N3.frac (827038778764638698125007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9bb0f018fe55efe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-455302468935428831721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-455302468935428831721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH5) = N3.frac (-455302468935428831721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-455302468935428831721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827038778764638698125007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH5)) = N3.frac (827038778764638698125007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827038778764638698125007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827038778764638698125007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH5)) = q11EdgeS001G027082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 4 1 q11EdgeS001G027082P05AtanH5 q11EdgeS001G027082P05AtanH4 q11EdgeS001G027082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1de2b4aa604e49e3 : q11EdgeS001G027082P05AtanH3 = N3.frac (62506024080713548837348278373064772240999225975) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanH3_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 3 3 = q11EdgeS001G027082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH3 = N3.frac (62506024080713548837348278373064772240999225975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1de2b4aa604e49e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH4 = N3.frac (827038778764638698125007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9bb0f018fe55efe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-455302468935428831721 : Int) * (827038778764638698125007 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-41839199764097989888043468959001965691660783 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH4) = N3.frac (-41839199764097989888043468959001965691660783) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-41839199764097989888043468959001965691660783 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62506024080713548837348278373064772240999225975 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH4)) = N3.frac (62506024080713548837348278373064772240999225975) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62506024080713548837348278373064772240999225975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62506024080713548837348278373064772240999225975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH4)) = q11EdgeS001G027082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 3 2 q11EdgeS001G027082P05AtanH4 q11EdgeS001G027082P05AtanH3 q11EdgeS001G027082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_94317988b891a0ce : q11EdgeS001G027082P05AtanH2 = N3.frac (33072358558493156991689613738629265022844504384249154980162350191269237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanH2_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 2 4 = q11EdgeS001G027082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH2 = N3.frac (33072358558493156991689613738629265022844504384249154980162350191269237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94317988b891a0ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH3 = N3.frac (62506024080713548837348278373064772240999225975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1de2b4aa604e49e3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-455302468935428831721 : Int) * (62506024080713548837348278373064772240999225975 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-28459147087286247068029769715783993415291508864166063311459527152975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH3) = N3.frac (-28459147087286247068029769715783993415291508864166063311459527152975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-28459147087286247068029769715783993415291508864166063311459527152975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33072358558493156991689613738629265022844504384249154980162350191269237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH3)) = N3.frac (33072358558493156991689613738629265022844504384249154980162350191269237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33072358558493156991689613738629265022844504384249154980162350191269237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33072358558493156991689613738629265022844504384249154980162350191269237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH3)) = q11EdgeS001G027082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 2 3 q11EdgeS001G027082P05AtanH3 q11EdgeS001G027082P05AtanH2 q11EdgeS001G027082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2e1956335f81d4a : q11EdgeS001G027082P05AtanH1 = N3.frac (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanH1_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 1 5 = q11EdgeS001G027082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH1 = N3.frac (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2e1956335f81d4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH2 = N3.frac (33072358558493156991689613738629265022844504384249154980162350191269237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_94317988b891a0ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-455302468935428831721 : Int) * (33072358558493156991689613738629265022844504384249154980162350191269237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-15057926505199694468057006112073869587302903654645783701785858599639891828905579261077066877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH2) = N3.frac (-15057926505199694468057006112073869587302903654645783701785858599639891828905579261077066877) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-15057926505199694468057006112073869587302903654645783701785858599639891828905579261077066877 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH2)) = N3.frac (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH2)) = q11EdgeS001G027082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 1 4 q11EdgeS001G027082P05AtanH2 q11EdgeS001G027082P05AtanH1 q11EdgeS001G027082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e19ec6b8769da9c0 : q11EdgeS001G027082P05AtanH0 = N3.frac (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanH0_exact : hsum (-q11EdgeS001G027082P05AtanDown ^ 2) 0 6 = q11EdgeS001G027082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge8 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (-455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P05AtanH0 = N3.frac (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e19ec6b8769da9c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P05AtanH1 = N3.frac (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2e1956335f81d4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-455302468935428831721 : Int) * (12502967834704835208009454422265547863315136594018229952813267592224069131055437372306496635529 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1897544041387121372134394334429710021893988933607500050901804066540160048478289230583503397150466150827769870271803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH1) = N3.frac (-1897544041387121372134394334429710021893988933607500050901804066540160048478289230583503397150466150827769870271803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1897544041387121372134394334429710021893988933607500050901804066540160048478289230583503397150466150827769870271803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH1)) = N3.frac (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P05AtanDown ^ 2)) * q11EdgeS001G027082P05AtanH1)) = q11EdgeS001G027082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P05AtanDown ^ 2) 0 5 q11EdgeS001G027082P05AtanH1 q11EdgeS001G027082P05AtanH0 q11EdgeS001G027082P05AtanH1_exact hBridge33
theorem q11EdgeS001G027082P05AtanP0_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50ac5199c6e948cb : q11EdgeS001G027082P05AtanP1 = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP1_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP1 = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_50ac5199c6e948cb
  have hBridge2 : q11EdgeS001G027082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP0 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455302468935428831721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (455302468935428831721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP0 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 0 q11EdgeS001G027082P05AtanP0 q11EdgeS001G027082P05AtanP1 q11EdgeS001G027082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cec73939467ec2f4 : q11EdgeS001G027082P05AtanP2 = N3.frac (207300338218697136316883074070914935821841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP2_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP2 = N3.frac (207300338218697136316883074070914935821841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cec73939467ec2f4
  have hBridge2 : q11EdgeS001G027082P05AtanP1 = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_50ac5199c6e948cb
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (455302468935428831721 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (207300338218697136316883074070914935821841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP1 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (207300338218697136316883074070914935821841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207300338218697136316883074070914935821841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (207300338218697136316883074070914935821841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP1 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 1 q11EdgeS001G027082P05AtanP1 q11EdgeS001G027082P05AtanP2 q11EdgeS001G027082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c64ed2bc49e3c082 : q11EdgeS001G027082P05AtanP3 = N3.frac (94384355802122243104893322115544592124060881524982419625418361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP3_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP3 = N3.frac (94384355802122243104893322115544592124060881524982419625418361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c64ed2bc49e3c082
  have hBridge2 : q11EdgeS001G027082P05AtanP2 = N3.frac (207300338218697136316883074070914935821841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cec73939467ec2f4
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207300338218697136316883074070914935821841 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (94384355802122243104893322115544592124060881524982419625418361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP2 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (94384355802122243104893322115544592124060881524982419625418361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94384355802122243104893322115544592124060881524982419625418361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (94384355802122243104893322115544592124060881524982419625418361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP2 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 2 q11EdgeS001G027082P05AtanP2 q11EdgeS001G027082P05AtanP3 q11EdgeS001G027082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b81a9aabea3ef0cd : q11EdgeS001G027082P05AtanP4 = N3.frac (42973430225586224604072310155964741923016691524869827611256312961083827866092629281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP4_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP4 = N3.frac (42973430225586224604072310155964741923016691524869827611256312961083827866092629281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b81a9aabea3ef0cd
  have hBridge2 : q11EdgeS001G027082P05AtanP3 = N3.frac (94384355802122243104893322115544592124060881524982419625418361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c64ed2bc49e3c082
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94384355802122243104893322115544592124060881524982419625418361 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (42973430225586224604072310155964741923016691524869827611256312961083827866092629281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP3 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (42973430225586224604072310155964741923016691524869827611256312961083827866092629281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42973430225586224604072310155964741923016691524869827611256312961083827866092629281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (42973430225586224604072310155964741923016691524869827611256312961083827866092629281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP3 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 3 q11EdgeS001G027082P05AtanP3 q11EdgeS001G027082P05AtanP4 q11EdgeS001G027082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5fa42ac8ec292aae : q11EdgeS001G027082P05AtanP5 = N3.frac (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP5_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP5 = N3.frac (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5fa42ac8ec292aae
  have hBridge2 : q11EdgeS001G027082P05AtanP4 = N3.frac (42973430225586224604072310155964741923016691524869827611256312961083827866092629281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b81a9aabea3ef0cd
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42973430225586224604072310155964741923016691524869827611256312961083827866092629281 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP4 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP4 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 4 q11EdgeS001G027082P05AtanP4 q11EdgeS001G027082P05AtanP5 q11EdgeS001G027082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2eeebcc3a9dbd83 : q11EdgeS001G027082P05AtanP6 = N3.frac (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanP6_exact : (q11EdgeS001G027082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P05AtanP6 = N3.frac (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2eeebcc3a9dbd83
  have hBridge2 : q11EdgeS001G027082P05AtanP5 = N3.frac (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5fa42ac8ec292aae
  have hBridge3 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21337817811 : Int) * (21337817811 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455302468935428831721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P05AtanDown ^ 2) = (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanDown) := pow_two q11EdgeS001G027082P05AtanDown
  have hBridge10 : (q11EdgeS001G027082P05AtanDown ^ 2) = N3.frac (455302468935428831721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19565908880333790440000477228210678786732227493182690563231168730762015764591742866974058145494986222601 : Int) * (455302468935428831721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P05AtanP5 * (q11EdgeS001G027082P05AtanDown ^ 2)) = N3.frac (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P05AtanP5 * (q11EdgeS001G027082P05AtanDown ^ 2)) = q11EdgeS001G027082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P05AtanDown ^ 2) 5 q11EdgeS001G027082P05AtanP5 q11EdgeS001G027082P05AtanP6 q11EdgeS001G027082P05AtanP5_exact hBridge19
def q11EdgeS001G027082P05AtanSeries : QI := ⟨((19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Rat) / (5005 * 2 ^ 494)), ((19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G027082P05AtanShifted : QI := ⟨((19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Rat) / (5005 * 2 ^ 494)), ((19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G027082P05AtanPositive : QI := ⟨((7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G027082P05AtanValue : QI := ⟨((820964188265 : Rat) / 549755813888), ((410482094133 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_60889e850184fe6c : q11EdgeS001G027082P05AtanSeries.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63fb1c7ac56caa06 : q11EdgeS001G027082P05AtanSeries.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanSeries_exact : atser q11EdgeS001G027082P05AtanRatio = q11EdgeS001G027082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P05AtanRatio q11EdgeS001G027082P05AtanDown q11EdgeS001G027082P05AtanUp q11EdgeS001G027082P05AtanH0 q11EdgeS001G027082P05AtanP6 q11EdgeS001G027082P05AtanSeries
    q11EdgeS001G027082P05AtanDown_exact q11EdgeS001G027082P05AtanUp_exact q11EdgeS001G027082P05AtanH0_exact q11EdgeS001G027082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05AtanDown = N3.frac (21337817811) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G027082P05AtanUp = N3.frac (85351271245) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P05AtanH0 = N3.frac (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e19ec6b8769da9c0
  have hBridge7 : q11EdgeS001G027082P05AtanP6 = N3.frac (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2eeebcc3a9dbd83
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21337817811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21337817811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21337817811 : Int) * (946213230059355034673330008075275997162837237261967310396604005973122520078173341106572278361017816456081716146485957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (20190125513364346446025103612989398001001973868542438948680422432567244096209252230209196410370575852064909342061934338335980127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) = N3.frac (20190125513364346446025103612989398001001973868542438948680422432567244096209252230209196410370575852064909342061934338335980127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21337817811 : Int) * (8908406620181606736617199986991406235822008393512857467527341903223156942943666340509722954196148634230931480738644275926321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) = N3.frac (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat)) = N3.frac (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((20190125513364346446025103612989398001001973868542438948680422432567244096209252230209196410370575852064909342061934338335980127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) - ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat))) = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((20190125513364346446025103612989398001001973868542438948680422432567244096209252230209196410370575852064909342061934338335980127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (190085957447741400279188075771374196282659316924890146928109270192081716524791674410169557270722117515096094036825647266853850757503331 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (19831795777922633558343639982355082846347523926936125315780693651305716403192573370950422120073012002077052601865478817853467731774978878183370676415971 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) + ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat))) = N3.frac (19831795777922633558343639982355082846347523926936125315780693651305716403192573370950422120073012002077052601865478817853467731774978878183370676415971) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85351271245 : Int) * 274877906944 - (21337817811 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G027082P05AtanUp - q11EdgeS001G027082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((19831795777922633558343639982355082846347523926936125315780693651305716403192573370950422120073012002077052601865478817853467731774978878183370676415971 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) + ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P05AtanUp - q11EdgeS001G027082P05AtanDown)) = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P05AtanSeries.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60889e850184fe6c
  have hBridge52 : q11EdgeS001G027082P05AtanSeries.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63fb1c7ac56caa06
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) - ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat))) = q11EdgeS001G027082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanH0) + ((q11EdgeS001G027082P05AtanDown * q11EdgeS001G027082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P05AtanUp - q11EdgeS001G027082P05AtanDown)) = q11EdgeS001G027082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e5413790f73231f1 : q11EdgeS001G027082P05AtanShifted.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b20e01ce2094ea64 : q11EdgeS001G027082P05AtanShifted.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanShifted_exact : atanS q11EdgeS001G027082P05AtanReduced = q11EdgeS001G027082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P05AtanReduced q11EdgeS001G027082P05AtanRatio q11EdgeS001G027082P05AtanIndex q11EdgeS001G027082P05AtanSeries q11EdgeS001G027082P05AtanShifted
    q11EdgeS001G027082P05AtanIndex_exact q11EdgeS001G027082P05AtanRatio_exact q11EdgeS001G027082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05AtanSeries.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_60889e850184fe6c
  have hBridge5 : q11EdgeS001G027082P05AtanSeries.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63fb1c7ac56caa06
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P05AtanSeries.lo) = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P05AtanSeries.hi) = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P05AtanShifted.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5413790f73231f1
  have hBridge17 : q11EdgeS001G027082P05AtanShifted.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b20e01ce2094ea64
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P05AtanSeries.lo) = q11EdgeS001G027082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P05AtanSeries.hi) = q11EdgeS001G027082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eca6268e7e8680ce : q11EdgeS001G027082P05AtanPositive.lo = N3.frac (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_877c3c700950edc9 : q11EdgeS001G027082P05AtanPositive.hi = N3.frac (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G027082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P05AtanPositive_exact : atanP q11EdgeS001G027082P05AtanMagnitude = q11EdgeS001G027082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P05AtanMagnitude q11EdgeS001G027082P05AtanReduced q11EdgeS001G027082P05AtanShifted q11EdgeS001G027082P05AtanPositive
    q11EdgeS001G027082P05AtanReduced_exact q11EdgeS001G027082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05AtanMagnitude = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1426244918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426244918749999999 rfl
  have hInt7 : (1 : Int) * 1426244918750000000 < (18373163625627649129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16946918706877649128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P05AtanShifted.lo = N3.frac (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5413790f73231f1
  have hBridge24 : q11EdgeS001G027082P05AtanShifted.hi = N3.frac (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b20e01ce2094ea64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (19831795778155454538510008781535842248490209539380283716436055372375083343794115747718905742872857519441685347185902268774386913890648681777048523025891 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P05AtanShifted.hi) = N3.frac (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (19831795777922487192156405221476867871529179968804987668106661485892581759054525468028698030483716171517954145834992193861059376026583400718287398851101 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P05AtanShifted.lo) = N3.frac (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P05AtanPositive.lo = N3.frac (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eca6268e7e8680ce
  have hBridge46 : q11EdgeS001G027082P05AtanPositive.hi = N3.frac (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_877c3c700950edc9
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P05AtanShifted.hi) = q11EdgeS001G027082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P05AtanShifted.lo) = q11EdgeS001G027082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P05AtanValue_exact : atanI q11EdgeS001G027082P05AtanArgument = q11EdgeS001G027082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P05AtanArgument q11EdgeS001G027082P05AtanMagnitude q11EdgeS001G027082P05AtanPositive q11EdgeS001G027082P05AtanValue
    q11EdgeS001G027082P05AtanMagnitude_exact q11EdgeS001G027082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05AtanArgument = N3.frac (18373163625627649129) (1426244918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1426244918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426244918749999999 rfl
  have hInt7 : (0 : Int) * 1426244918750000000 ≤ (18373163625627649129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18373163625627649129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P05AtanPositive.lo = N3.frac (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eca6268e7e8680ce
  have hBridge10 : q11EdgeS001G027082P05AtanPositive.hi = N3.frac (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_877c3c700950edc9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1641928376530 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1981316426069545124917025421522262650966345070062911317384879078427781515089657324062924509159045366119383401699652776177233453286371042297214309165709442032894738432 rfl
  have hInt13 : (7291324119315790715666212016360274269652498014921487111456217215201527659622219067659641960233585953171662406788913781023298544757773720998481173333963957940037025257 : Int) * 1099511627776 < ((1641928376530 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2901293415909061474478253995701111524118571712449020123255771103736276470158132341156491755163697545022783407757422269945178146174515791439655169234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P05AtanPositive.lo) = N3.frac (1641928376530) 1099511627776 := root129_rdn_cert (1641928376530 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1641928376532 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1984385974334894133114807723571857382200764818225520727815712072864305882501624091573874853203142163661994908724368237011169250664129572803953844598469607343075098623 rfl
  have hInt17 : (7291324119320234215186200084644778477747150299507895731300326832654479269049001539908547571822520621177090909034731560423395051142859413632099997157966504596514341399 : Int) * 1099511627776 ≤ (1641928376532 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2898223867643712466280471693651516792884151964286410712824938109299752102746165573645541411119600747480171900732706809111242348796757260932915633801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G027082P05AtanPositive.hi) = N3.frac (1641928376532) 1099511627776 := root129_rup_cert (1641928376532 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P05AtanValue.lo = N3.frac (820964188265) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G027082P05AtanValue.hi = N3.frac (410482094133) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641928376530 : Int) * 549755813888 = (820964188265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P05AtanPositive.lo) = q11EdgeS001G027082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641928376532 : Int) * 274877906944 = (410482094133 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P05AtanPositive.hi) = q11EdgeS001G027082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P05 : EV := ⟨⟨((-770030287511 : Rat) / 1099511627776), ((-770030287509 : Rat) / 1099511627776)⟩, ⟨((933937370037 : Rat) / 2199023255552), ((933937370039 : Rat) / 2199023255552)⟩, ⟨((820964188265 : Rat) / 549755813888), ((410482094133 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G027082P05AtU_exact : edge q11EdgeS001G027082P05U q11EdgeS001G027082Y = q11EdgeS001G027082P05 := by
  refine q11Edge082_exact q11EdgeS001G027082P05U q11EdgeS001G027082Y q11EdgeS001G027082P05LogArgument q11EdgeS001G027082P05AtanArgument q11EdgeS001G027082P05LogValue q11EdgeS001G027082P05AtanValue q11EdgeS001G027082P05
    q11EdgeS001G027082P05LogArgument_exact q11EdgeS001G027082P05AtanArgument_exact q11EdgeS001G027082P05LogValue_exact q11EdgeS001G027082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P05U = N3.frac (238851127133159438677) (156669550201756302500) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (156669550201756302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156669550201756302499 rfl
  have hInt18 : (0 : Int) * 156669550201756302500 ≤ (238851127133159438677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238851127133159438677 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P05LogValue.lo = N3.frac (933937370037) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G027082P05LogValue.hi = N3.frac (933937370039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (933937370037 : Int) * (2199023255552 : Int) = (933937370037 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) = N3.frac (933937370037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (933937370039 : Int) * (2199023255552 : Int) = (933937370039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) = N3.frac (933937370039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P05AtanValue.lo = N3.frac (820964188265) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G027082P05AtanValue.hi = N3.frac (410482094133) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((933937370037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265085885515 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1265085885515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238851127133159438677 : Int) * (-1265085885515 : Int) * (68903996866106728550336823296000 : Int) = (-60433437935101770359674577012731 : Int) * 156669550201756302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) - (1 : Rat))) = N3.frac (-60433437935101770359674577012731) (68903996866106728550336823296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (820964188265 : Int) * (1076624951032917633599012864 : Int) = (190270600323159627126171875 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.lo) = N3.frac (190270600323159627126171875) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68903996866106728550336823296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-60433437935101770359674577012731 : Int) * 1076624951032917633599012864 + (190270600323159627126171875 : Int) * 68903996866106728550336823296000) * (68903996866106728550336823296000 : Int) = (-48256119514419554223599577012731 : Int) * 68903996866106728550336823296000 * 1076624951032917633599012864 := rfl
  have hBridge57 : ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.lo)) = N3.frac (-48256119514419554223599577012731) (68903996866106728550336823296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((933937370039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1265085885513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1265085885513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156669550201756302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238851127133159438677 : Int) * (-1265085885513 : Int) * (344519984330533642751684116480000 : Int) = (-302167189675031149544106566186301 : Int) * 156669550201756302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302167189675031149544106566186301) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (410482094133 : Int) * (538312475516458816799506432 : Int) = (95135300161695695962734375 : Int) * 62667820080702521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.hi) = N3.frac (95135300161695695962734375) (538312475516458816799506432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538312475516458816799506432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344519984330533642751684116480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302167189675031149544106566186301 : Int) * 538312475516458816799506432 + (95135300161695695962734375 : Int) * 344519984330533642751684116480000) * (344519984330533642751684116480000 : Int) = (-241280597571545904127956566186301 : Int) * 344519984330533642751684116480000 * 538312475516458816799506432 := rfl
  have hBridge77 : ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.hi)) = N3.frac (-241280597571545904127956566186301) (344519984330533642751684116480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68903996866106728550336823296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-770030287511 : Int) * 68903996866106728550336823296000 ≤ (-48256119514419554223599577012731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12564388633229483216349371039744 rfl
  have hInt80 : (-48256119514419554223599577012731 : Int) * 1099511627776 < ((-770030287511 : Int)+1) * 68903996866106728550336823296000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56339608232877245333987452256255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.lo))) = N3.frac (-770030287511) 1099511627776 := root129_rdn_cert (-770030287511 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344519984330533642751684116480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-770030287509 : Int)-1) * 344519984330533642751684116480000 < (-241280597571545904127956566186301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325086131371785873667436182503423 rfl
  have hInt84 : (-241280597571545904127956566186301 : Int) * 1099511627776 ≤ (-770030287509 : Int) * 344519984330533642751684116480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19433852958747769084247933976576 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.hi))) = N3.frac (-770030287509) 1099511627776 := root129_rup_cert (-770030287509 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P05.g.lo = N3.frac (-770030287511) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-770030287511 : Int) * 1099511627776 = (-770030287511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.lo))) = q11EdgeS001G027082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P05.g.hi = N3.frac (-770030287509) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-770030287509 : Int) * 1099511627776 = (-770030287509 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P05AtanValue.hi))) = q11EdgeS001G027082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P05.l.lo = N3.frac (933937370037) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (933937370037 : Int) * 2199023255552 = (933937370037 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.lo) = q11EdgeS001G027082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P05.l.hi = N3.frac (933937370039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (933937370039 : Int) * 2199023255552 = (933937370039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P05LogValue.hi) = q11EdgeS001G027082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P05.a.lo = N3.frac (820964188265) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820964188265 : Int) * 549755813888 = (820964188265 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G027082P05AtanValue.lo = q11EdgeS001G027082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P05.a.hi = N3.frac (410482094133) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410482094133 : Int) * 274877906944 = (410482094133 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G027082P05AtanValue.hi = q11EdgeS001G027082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P05_exact : edge (q11EdgeS001G027082X - pinnedEdge 5) q11EdgeS001G027082Y = q11EdgeS001G027082P05 := by
  rw [q11EdgeS001G027082P05U_exact]
  exact q11EdgeS001G027082P05AtU_exact

end Li2Lean.P0.Q11Data
end
