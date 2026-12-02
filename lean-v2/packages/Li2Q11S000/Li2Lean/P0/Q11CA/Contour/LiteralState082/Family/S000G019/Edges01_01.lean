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
def q11EdgeS000G019082P01U : Rat := ((317387890595714461463 : Rat) / 156284956976933622500)
def q11EdgeS000G019082P01LogArgument : Rat := ((100763716515974963811120548236152112100369 : Rat) / 24424987777281993369065522770972506250000)
def q11EdgeS000G019082P01AtanArgument : Rat := ((317387890595714461463 : Rat) / 5351954706250000000)
theorem q11EdgeS000G019082P01U_exact : q11EdgeS000G019082X - pinnedEdge 1 = q11EdgeS000G019082P01U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (12 : Int) * 312569913953867245000) * (156284956976933622500 : Int) = (317387890595714461463 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 1) = N3.frac (317387890595714461463) (156284956976933622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P01U = N3.frac (317387890595714461463) (156284956976933622500) := rfl
  have hInt9 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317387890595714461463 : Int) * 156284956976933622500 = (317387890595714461463 : Int) * 156284956976933622500 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 1) = q11EdgeS000G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P01LogArgument_exact : q11EdgeS000G019082P01U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P01LogArgument := by
  have hBridge1 : q11EdgeS000G019082P01U = N3.frac (317387890595714461463) (156284956976933622500) := rfl
  have hInt2 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317387890595714461463 : Int) * (317387890595714461463 : Int) * (24424987777281993369065522770972506250000 : Int) = (100735073096797212287331485736152112100369 : Int) * 156284956976933622500 * 156284956976933622500 := rfl
  have hBridge6 : (q11EdgeS000G019082P01U * q11EdgeS000G019082P01U) = N3.frac (100735073096797212287331485736152112100369) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01U ^ 2) = (q11EdgeS000G019082P01U * q11EdgeS000G019082P01U) := pow_two q11EdgeS000G019082P01U
  have hBridge8 : (q11EdgeS000G019082P01U ^ 2) = N3.frac (100735073096797212287331485736152112100369) (24424987777281993369065522770972506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((100735073096797212287331485736152112100369 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 24424987777281993369065522770972506250000) * (24424987777281993369065522770972506250000 : Int) = (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P01U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P01LogArgument = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := rfl
  have hInt23 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 = (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 := rfl
  have hBridge26 : ((q11EdgeS000G019082P01U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P01AtanArgument_exact : q11EdgeS000G019082P01U / q11EdgeS000G019082Y = q11EdgeS000G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P01U = N3.frac (317387890595714461463) (156284956976933622500) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317387890595714461463 : Int) * 62513982790773449 * (5351954706250000000 : Int) = (317387890595714461463 : Int) * 156284956976933622500 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P01U / q11EdgeS000G019082Y) = N3.frac (317387890595714461463) (5351954706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P01AtanArgument = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hInt10 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317387890595714461463 : Int) * 5351954706250000000 = (317387890595714461463 : Int) * 5351954706250000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P01U / q11EdgeS000G019082Y) = q11EdgeS000G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P01LogK : Int := 2
def q11EdgeS000G019082P01LogDown : Rat := ((566995565041 : Rat) / 549755813888)
def q11EdgeS000G019082P01LogUp : Rat := ((1133991130083 : Rat) / 1099511627776)
def q11EdgeS000G019082P01LogY : Rat := ((17239751153 : Rat) / 1116751378929)
theorem q11EdgeS000G019082P01LogK_exact : logRed q11EdgeS000G019082P01LogArgument = q11EdgeS000G019082P01LogK := by
  have hBridge1 : q11EdgeS000G019082P01LogArgument = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := rfl
  have hInt2 : (24424987777281993369065522770972506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11381212713764053074316112370856638200271 : Int) * 100763716515974963811120548236152112100369 + (46952461223517887632883947721749403166700 : Int) * 24424987777281993369065522770972506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P01LogArgument.num = (100763716515974963811120548236152112100369 : Int) ∧ q11EdgeS000G019082P01LogArgument.den = (24424987777281993369065522770972506250000 : Nat) := N3.canonical hInt2 (-11381212713764053074316112370856638200271) (46952461223517887632883947721749403166700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100763716515974963811120548236152112100369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100763716515974963811120548236152112100369 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100763716515974963811120548236152112100369 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24424987777281993369065522770972506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24424987777281993369065522770972506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24424987777281993369065522770972506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100763716515974963811120548236152112100369 : Int) * 1 * (97699951109127973476262091083890025000000 : Int) = (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P01LogArgument / pow2z (2 : Int)) = N3.frac (100763716515974963811120548236152112100369) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100763716515974963811120548236152112100369 : Int) * 3 ≤ (4 : Int) * 97699951109127973476262091083890025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88508654888587002471686719627103763698893 rfl
  have hBridge42 : (q11EdgeS000G019082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt45 : (2 : Int) * 97699951109127973476262091083890025000000 ≤ (100763716515974963811120548236152112100369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106891247329668944480837462540676286301107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100763716515974963811120548236152112100369 : Int) - (Nat.log2 24424987777281993369065522770972506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G019082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G019082P01LogDown_exact : rdn (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK) = q11EdgeS000G019082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogArgument = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := rfl
  have hInt10 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100763716515974963811120548236152112100369 : Int) * 1 * (97699951109127973476262091083890025000000 : Int) = (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK) = N3.frac (100763716515974963811120548236152112100369) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97699951109127973476262091083890025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133991130082 : Int) * 97699951109127973476262091083890025000000 ≤ (100763716515974963811120548236152112100369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42868019722875932256268711859913430249344 rfl
  have hInt18 : (100763716515974963811120548236152112100369 : Int) * 1099511627776 < ((1133991130082 : Int)+1) * 97699951109127973476262091083890025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54831931386252041219993379223976594750655 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK)) = N3.frac (1133991130082) 1099511627776 := root129_rdn_cert (1133991130082 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P01LogDown = N3.frac (566995565041) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133991130082 : Int) * 549755813888 = (566995565041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK)) = q11EdgeS000G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P01LogUp_exact : rup (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK) = q11EdgeS000G019082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogArgument = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := rfl
  have hInt10 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100763716515974963811120548236152112100369 : Int) * 1 * (97699951109127973476262091083890025000000 : Int) = (100763716515974963811120548236152112100369 : Int) * 24424987777281993369065522770972506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK) = N3.frac (100763716515974963811120548236152112100369) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97699951109127973476262091083890025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133991130083 : Int)-1) * 97699951109127973476262091083890025000000 < (100763716515974963811120548236152112100369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42868019722875932256268711859913430249343 rfl
  have hInt18 : (100763716515974963811120548236152112100369 : Int) * 1099511627776 ≤ (1133991130083 : Int) * 97699951109127973476262091083890025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54831931386252041219993379223976594750656 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK)) = N3.frac (1133991130083) 1099511627776 := root129_rup_cert (1133991130083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P01LogUp = N3.frac (1133991130083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133991130083 : Int) * 1099511627776 = (1133991130083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P01LogArgument / pow2z q11EdgeS000G019082P01LogK)) = q11EdgeS000G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P01LogY_exact : logCoordinate q11EdgeS000G019082P01LogDown = q11EdgeS000G019082P01LogY := by
  have hBridge1 : q11EdgeS000G019082P01LogDown = N3.frac (566995565041) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566995565041 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17239751153 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P01LogDown - (1 : Rat)) = N3.frac (17239751153) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566995565041 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116751378929 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P01LogDown + (1 : Rat)) = N3.frac (1116751378929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17239751153 : Int) * 549755813888 * (1116751378929 : Int) = (17239751153 : Int) * 549755813888 * (1116751378929 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P01LogDown - (1 : Rat)) / (q11EdgeS000G019082P01LogDown + (1 : Rat))) = N3.frac (17239751153) (1116751378929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P01LogDown = ((q11EdgeS000G019082P01LogDown - (1 : Rat)) / (q11EdgeS000G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P01LogDown = N3.frac (17239751153) (1116751378929) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt23 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17239751153 : Int) * 1116751378929 = (17239751153 : Int) * 1116751378929 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P01LogDown = q11EdgeS000G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P01LogH0 : Rat := ((387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564 : Rat) / 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795)
def q11EdgeS000G019082P01LogH1 : Rat := ((103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041 : Rat) / 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995)
def q11EdgeS000G019082P01LogH2 : Rat := ((49794616233707551636481231531308818883937092589021631877500323824819576864 : Rat) / 248930699317465916210106927053288637126885349987007404627478985034855773195)
def q11EdgeS000G019082P01LogH3 : Rat := ((5703979118518765316501499991595939013819391188605 : Rat) / 39920452927632031078633059035984125913292841282479)
def q11EdgeS000G019082P01LogH4 : Rat := ((508190553589496617797116 : Rat) / 4572823355246017465685817)
def q11EdgeS000G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P01LogP1 : Rat := ((297209019817364829409 : Rat) / 1247133642339822945187041)
def q11EdgeS000G019082P01LogP2 : Rat := ((88333201460798759895587743896803671289281 : Rat) / 1555342321855793418648041261142238671946474335681)
def q11EdgeS000G019082P01LogP3 : Rat := ((26253424223493818528140783774928083321487784909067075655264929 : Rat) / 1939719734941292853585248782233417951638067662236421334759576506765109921)
def q11EdgeS000G019082P01LogP4 : Rat := ((7802754480314060169150879510857287635659294048618031176976966603498766584785496961 : Rat) / 2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761)
def q11EdgeS000G019082P01LogP5 : Rat := ((2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049 : Rat) / 3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201)
def q11EdgeS000G019082P01LogP6 : Rat := ((689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041 : Rat) / 3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241)
theorem q11EdgeS000G019082P01LogH6_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 6 0 = q11EdgeS000G019082P01LogH6 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P01LogH5_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 5 1 = q11EdgeS000G019082P01LogH5 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247133642339822945187041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH6)) = q11EdgeS000G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 5 0 q11EdgeS000G019082P01LogH6 q11EdgeS000G019082P01LogH5 q11EdgeS000G019082P01LogH6_exact hBridge32
theorem q11EdgeS000G019082P01LogH4_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 4 2 = q11EdgeS000G019082P01LogH4 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH4 = N3.frac (508190553589496617797116) (4572823355246017465685817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13718470065738052397057451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (1 : Int) * (13718470065738052397057451 : Int) = (297209019817364829409 : Int) * 1247133642339822945187041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH5) = N3.frac (297209019817364829409) (13718470065738052397057451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13718470065738052397057451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4572823355246017465685817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13718470065738052397057451 + (297209019817364829409 : Int) * 9) * (4572823355246017465685817 : Int) = (508190553589496617797116 : Int) * 9 * 13718470065738052397057451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH5)) = N3.frac (508190553589496617797116) (4572823355246017465685817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4572823355246017465685817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4572823355246017465685817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508190553589496617797116 : Int) * 4572823355246017465685817 = (508190553589496617797116 : Int) * 4572823355246017465685817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH5)) = q11EdgeS000G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 4 1 q11EdgeS000G019082P01LogH5 q11EdgeS000G019082P01LogH4 q11EdgeS000G019082P01LogH5_exact hBridge32
theorem q11EdgeS000G019082P01LogH3_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 3 3 = q11EdgeS000G019082P01LogH3 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH3 = N3.frac (5703979118518765316501499991595939013819391188605) (39920452927632031078633059035984125913292841282479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH4 = N3.frac (508190553589496617797116) (4572823355246017465685817) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4572823355246017465685817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5702921846804575868376151290854875130470405897497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (508190553589496617797116 : Int) * (5702921846804575868376151290854875130470405897497 : Int) = (151038816312778303621242963009126192712184444 : Int) * 1247133642339822945187041 * 4572823355246017465685817 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH4) = N3.frac (151038816312778303621242963009126192712184444) (5702921846804575868376151290854875130470405897497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5702921846804575868376151290854875130470405897497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39920452927632031078633059035984125913292841282479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5702921846804575868376151290854875130470405897497 + (151038816312778303621242963009126192712184444 : Int) * 7) * (39920452927632031078633059035984125913292841282479 : Int) = (5703979118518765316501499991595939013819391188605 : Int) * 7 * 5702921846804575868376151290854875130470405897497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH4)) = N3.frac (5703979118518765316501499991595939013819391188605) (39920452927632031078633059035984125913292841282479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39920452927632031078633059035984125913292841282479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39920452927632031078633059035984125913292841282479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5703979118518765316501499991595939013819391188605 : Int) * 39920452927632031078633059035984125913292841282479 = (5703979118518765316501499991595939013819391188605 : Int) * 39920452927632031078633059035984125913292841282479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH4)) = q11EdgeS000G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 3 2 q11EdgeS000G019082P01LogH4 q11EdgeS000G019082P01LogH3 q11EdgeS000G019082P01LogH4_exact hBridge32
theorem q11EdgeS000G019082P01LogH2_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 2 4 = q11EdgeS000G019082P01LogH2 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH2 = N3.frac (49794616233707551636481231531308818883937092589021631877500323824819576864) (248930699317465916210106927053288637126885349987007404627478985034855773195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH3 = N3.frac (5703979118518765316501499991595939013819391188605) (39920452927632031078633059035984125913292841282479) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39920452927632031078633059035984125913292841282479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49786139863493183242021385410657727425377069997401480925495797006971154639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (5703979118518765316501499991595939013819391188605 : Int) * (49786139863493183242021385410657727425377069997401480925495797006971154639 : Int) = (1695274042873678891969224130218291712004518324030190400905363569684445 : Int) * 1247133642339822945187041 * 39920452927632031078633059035984125913292841282479 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH3) = N3.frac (1695274042873678891969224130218291712004518324030190400905363569684445) (49786139863493183242021385410657727425377069997401480925495797006971154639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49786139863493183242021385410657727425377069997401480925495797006971154639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248930699317465916210106927053288637126885349987007404627478985034855773195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49786139863493183242021385410657727425377069997401480925495797006971154639 + (1695274042873678891969224130218291712004518324030190400905363569684445 : Int) * 5) * (248930699317465916210106927053288637126885349987007404627478985034855773195 : Int) = (49794616233707551636481231531308818883937092589021631877500323824819576864 : Int) * 5 * 49786139863493183242021385410657727425377069997401480925495797006971154639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH3)) = N3.frac (49794616233707551636481231531308818883937092589021631877500323824819576864) (248930699317465916210106927053288637126885349987007404627478985034855773195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248930699317465916210106927053288637126885349987007404627478985034855773195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248930699317465916210106927053288637126885349987007404627478985034855773195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49794616233707551636481231531308818883937092589021631877500323824819576864 : Int) * 248930699317465916210106927053288637126885349987007404627478985034855773195 = (49794616233707551636481231531308818883937092589021631877500323824819576864 : Int) * 248930699317465916210106927053288637126885349987007404627478985034855773195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH3)) = q11EdgeS000G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 2 3 q11EdgeS000G019082P01LogH3 q11EdgeS000G019082P01LogH2 q11EdgeS000G019082P01LogH3_exact hBridge32
theorem q11EdgeS000G019082P01LogH1_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 1 5 = q11EdgeS000G019082P01LogH1 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH1 = N3.frac (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041) (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH2 = N3.frac (49794616233707551636481231531308818883937092589021631877500323824819576864) (248930699317465916210106927053288637126885349987007404627478985034855773195) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248930699317465916210106927053288637126885349987007404627478985034855773195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (49794616233707551636481231531308818883937092589021631877500323824819576864 : Int) * (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) = (14799409083002064158121426454279702438162082735661808834404103701920802860160448259646923193376 : Int) * 1247133642339822945187041 * 248930699317465916210106927053288637126885349987007404627478985034855773195 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH2) = N3.frac (14799409083002064158121426454279702438162082735661808834404103701920802860160448259646923193376) (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 + (14799409083002064158121426454279702438162082735661808834404103701920802860160448259646923193376 : Int) * 3) * (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) = (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041 : Int) * 3 * 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH2)) = N3.frac (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041) (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041 : Int) * 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 = (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041 : Int) * 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH2)) = q11EdgeS000G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 1 4 q11EdgeS000G019082P01LogH2 q11EdgeS000G019082P01LogH1 q11EdgeS000G019082P01LogH2_exact hBridge32
theorem q11EdgeS000G019082P01LogH0_exact : hsum (q11EdgeS000G019082P01LogY ^ 2) 0 6 = q11EdgeS000G019082P01LogH0 := by
  have hBridge1 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt2 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge6 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge8 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P01LogH0 = N3.frac (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564) (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P01LogH1 = N3.frac (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041) (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995) := rfl
  have hInt19 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (297209019817364829409 : Int) * (103498082652413183958660952646479647451528918413472286975776354306775109455690240290686786239582041 : Int) * (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) = (30760563698100333058368442638219114690494024015408530791015021798217587688236500077846850674072300981794202545425043769 : Int) * 1247133642339822945187041 * 310449849729990545683508493660076103247272268992209875500825850609219565958490239527281417949165995 := rfl
  have hBridge23 : ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH1) = N3.frac (30760563698100333058368442638219114690494024015408530791015021798217587688236500077846850674072300981794202545425043769) (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 + (30760563698100333058368442638219114690494024015408530791015021798217587688236500077846850674072300981794202545425043769 : Int) * 1) * (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) = (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564 : Int) * 1 * 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH1)) = N3.frac (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564) (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564 : Int) * 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 = (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564 : Int) * 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P01LogY ^ 2) * q11EdgeS000G019082P01LogH1)) = q11EdgeS000G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 0 5 q11EdgeS000G019082P01LogH1 q11EdgeS000G019082P01LogH0 q11EdgeS000G019082P01LogH1_exact hBridge32
theorem q11EdgeS000G019082P01LogP0_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P01LogP0 := by
  have hBridge1 : q11EdgeS000G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P01LogP1_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P01LogP1 := by
  have hBridge1 : q11EdgeS000G019082P01LogP1 = N3.frac (297209019817364829409) (1247133642339822945187041) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (297209019817364829409 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP0 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297209019817364829409 : Int) * 1247133642339822945187041 = (297209019817364829409 : Int) * 1247133642339822945187041 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP0 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 0 q11EdgeS000G019082P01LogP0 q11EdgeS000G019082P01LogP1 q11EdgeS000G019082P01LogP0_exact hBridge19
theorem q11EdgeS000G019082P01LogP2_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P01LogP2 := by
  have hBridge1 : q11EdgeS000G019082P01LogP2 = N3.frac (88333201460798759895587743896803671289281) (1555342321855793418648041261142238671946474335681) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP1 = N3.frac (297209019817364829409) (1247133642339822945187041) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555342321855793418648041261142238671946474335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297209019817364829409 : Int) * (297209019817364829409 : Int) * (1555342321855793418648041261142238671946474335681 : Int) = (88333201460798759895587743896803671289281 : Int) * 1247133642339822945187041 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP1 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (88333201460798759895587743896803671289281) (1555342321855793418648041261142238671946474335681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555342321855793418648041261142238671946474335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555342321855793418648041261142238671946474335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88333201460798759895587743896803671289281 : Int) * 1555342321855793418648041261142238671946474335681 = (88333201460798759895587743896803671289281 : Int) * 1555342321855793418648041261142238671946474335681 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP1 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 1 q11EdgeS000G019082P01LogP1 q11EdgeS000G019082P01LogP2 q11EdgeS000G019082P01LogP1_exact hBridge19
theorem q11EdgeS000G019082P01LogP3_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P01LogP3 := by
  have hBridge1 : q11EdgeS000G019082P01LogP3 = N3.frac (26253424223493818528140783774928083321487784909067075655264929) (1939719734941292853585248782233417951638067662236421334759576506765109921) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP2 = N3.frac (88333201460798759895587743896803671289281) (1555342321855793418648041261142238671946474335681) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (1555342321855793418648041261142238671946474335681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1939719734941292853585248782233417951638067662236421334759576506765109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88333201460798759895587743896803671289281 : Int) * (297209019817364829409 : Int) * (1939719734941292853585248782233417951638067662236421334759576506765109921 : Int) = (26253424223493818528140783774928083321487784909067075655264929 : Int) * 1555342321855793418648041261142238671946474335681 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP2 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (26253424223493818528140783774928083321487784909067075655264929) (1939719734941292853585248782233417951638067662236421334759576506765109921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1939719734941292853585248782233417951638067662236421334759576506765109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1939719734941292853585248782233417951638067662236421334759576506765109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26253424223493818528140783774928083321487784909067075655264929 : Int) * 1939719734941292853585248782233417951638067662236421334759576506765109921 = (26253424223493818528140783774928083321487784909067075655264929 : Int) * 1939719734941292853585248782233417951638067662236421334759576506765109921 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP2 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 2 q11EdgeS000G019082P01LogP2 q11EdgeS000G019082P01LogP3 q11EdgeS000G019082P01LogP2_exact hBridge19
theorem q11EdgeS000G019082P01LogP4_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P01LogP4 := by
  have hBridge1 : q11EdgeS000G019082P01LogP4 = N3.frac (7802754480314060169150879510857287635659294048618031176976966603498766584785496961) (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP3 = N3.frac (26253424223493818528140783774928083321487784909067075655264929) (1939719734941292853585248782233417951638067662236421334759576506765109921) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (1939719734941292853585248782233417951638067662236421334759576506765109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26253424223493818528140783774928083321487784909067075655264929 : Int) * (297209019817364829409 : Int) * (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 : Int) = (7802754480314060169150879510857287635659294048618031176976966603498766584785496961 : Int) * 1939719734941292853585248782233417951638067662236421334759576506765109921 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP3 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (7802754480314060169150879510857287635659294048618031176976966603498766584785496961) (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7802754480314060169150879510857287635659294048618031176976966603498766584785496961 : Int) * 2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 = (7802754480314060169150879510857287635659294048618031176976966603498766584785496961 : Int) * 2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP3 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 3 q11EdgeS000G019082P01LogP3 q11EdgeS000G019082P01LogP4 q11EdgeS000G019082P01LogP3_exact hBridge19
theorem q11EdgeS000G019082P01LogP5_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P01LogP5 := by
  have hBridge1 : q11EdgeS000G019082P01LogP5 = N3.frac (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049) (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP4 = N3.frac (7802754480314060169150879510857287635659294048618031176976966603498766584785496961) (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7802754480314060169150879510857287635659294048618031176976966603498766584785496961 : Int) * (297209019817364829409 : Int) * (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 : Int) = (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049 : Int) * 2419089738155770485845520729818774830498225472666570458447993641110801812663560308004790269733761 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP4 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049) (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049 : Int) * 3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 = (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049 : Int) * 3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP4 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 4 q11EdgeS000G019082P01LogP4 q11EdgeS000G019082P01LogP5 q11EdgeS000G019082P01LogP4_exact hBridge19
theorem q11EdgeS000G019082P01LogP6_exact : (q11EdgeS000G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P01LogP6 := by
  have hBridge1 : q11EdgeS000G019082P01LogP6 = N3.frac (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041) (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241) := rfl
  have hBridge2 : q11EdgeS000G019082P01LogP5 = N3.frac (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049) (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201) := rfl
  have hBridge3 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hInt4 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge8 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge10 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge9.trans hBridge8
  have hInt11 : (3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2319049010969693719502519201311264622969308474087407177114785634992852180565137369321398517385052926049 : Int) * (297209019817364829409 : Int) * (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 : Int) = (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041 : Int) * 3016928196293094608820475476123885791245782030281647727960645544104180523749424609526330682432927613425357005787417391201 * 1247133642339822945187041 := rfl
  have hBridge15 : (q11EdgeS000G019082P01LogP5 * (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041) (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041 : Int) * 3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 = (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041 : Int) * 3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 := rfl
  have hBridge19 : (q11EdgeS000G019082P01LogP5 * (q11EdgeS000G019082P01LogY ^ 2)) = q11EdgeS000G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01LogY ^ 2) 5 q11EdgeS000G019082P01LogP5 q11EdgeS000G019082P01LogP6 q11EdgeS000G019082P01LogP5_exact hBridge19
def q11EdgeS000G019082P01LogPositive : QI := ⟨((389549173669 : Rat) / 274877906944), ((779098347339 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P01LogPositive_exact : logPos q11EdgeS000G019082P01LogArgument q11EdgeS000G019082P01LogK = q11EdgeS000G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P01LogArgument q11EdgeS000G019082P01LogK q11EdgeS000G019082P01LogDown q11EdgeS000G019082P01LogUp q11EdgeS000G019082P01LogY q11EdgeS000G019082P01LogH0 q11EdgeS000G019082P01LogP6 q11EdgeS000G019082P01LogPositive
    q11EdgeS000G019082P01LogDown_exact q11EdgeS000G019082P01LogUp_exact q11EdgeS000G019082P01LogY_exact q11EdgeS000G019082P01LogH0_exact q11EdgeS000G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01LogDown = N3.frac (566995565041) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G019082P01LogUp = N3.frac (1133991130083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G019082P01LogY = N3.frac (17239751153) (1116751378929) := rfl
  have hBridge7 : q11EdgeS000G019082P01LogH0 = N3.frac (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564) (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795) := rfl
  have hBridge8 : q11EdgeS000G019082P01LogP6 = N3.frac (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041) (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566995565041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566995565040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116751378929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116751378928 rfl
  have hInt15 : (0 : Int) * 1116751378929 ≤ (17239751153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17239751153 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17239751153 : Int) * (387203212421311908465019387878536895657899187910160200285740526515168051468864394722623617762899782690569276611930656914564 : Int) * (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) = (6675287027785615895732448452346360670871308218331947973290806171448695487299118292519997629512982809263191128696907476098902141492292 : Int) * 1116751378929 * 387172451857613808131961019435898676543208693886144791754949511493369833881176158222545770912225710389587482409385231870795 := rfl
  have hBridge21 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0) = N3.frac (6675287027785615895732448452346360670871308218331947973290806171448695487299118292519997629512982809263191128696907476098902141492292) (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6675287027785615895732448452346360670871308218331947973290806171448695487299118292519997629512982809263191128696907476098902141492292 : Int) * (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) = (13350574055571231791464896904692721341742616436663895946581612342897390974598236585039995259025965618526382257393814952197804282984584 : Int) * 1 * 432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) = N3.frac (13350574055571231791464896904692721341742616436663895946581612342897390974598236585039995259025965618526382257393814952197804282984584) (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4201791190260119512765097022499965563669830880394500476849917161604304381176617577261158651731938283617284802030128367123892624901842752480473352580239875889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17239751153 : Int) * (689242283458732008346158776560539775567641776355270731328996353249066677955311706638230720148101954669842141597477177375041 : Int) * (4201791190260119512765097022499965563669830880394500476849917161604304381176617577261158651731938283617284802030128367123892624901842752480473352580239875889 : Int) = (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 1116751378929 * 3762512650120719404030991664605919391353490468517790207371376137183773369593184524289962621086251311192165221516840497988396305583625243212626241 := rfl
  have hBridge31 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) = N3.frac (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273) (4201791190260119512765097022499965563669830880394500476849917161604304381176617577261158651731938283617284802030128367123892624901842752480473352580239875889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116751378929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17239751153 : Int) * (17239751153 : Int) * (1247133642339822945187041 : Int) = (297209019817364829409 : Int) * 1116751378929 * 1116751378929 := rfl
  have hBridge36 : (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) = N3.frac (297209019817364829409) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082P01LogY ^ 2) = (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogY) := pow_two q11EdgeS000G019082P01LogY
  have hBridge38 : (q11EdgeS000G019082P01LogY ^ 2) = N3.frac (297209019817364829409) (1247133642339822945187041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247133642339822945187041 - (297209019817364829409 : Int) * 1) * (1247133642339822945187041 : Int) = (1246836433320005580357632 : Int) * 1 * 1247133642339822945187041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2)) = N3.frac (1246836433320005580357632) (1247133642339822945187041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4201791190260119512765097022499965563669830880394500476849917161604304381176617577261158651731938283617284802030128367123892624901842752480473352580239875889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247133642339822945187041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4200789845898346479122174314825552777278572460408543493780903776355337426778748365527040555002274498309321312860274176788347308075286678776570464480398409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246836433320005580357632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 1247133642339822945187041 * (4200789845898346479122174314825552777278572460408543493780903776355337426778748365527040555002274498309321312860274176788347308075286678776570464480398409728 : Int) = (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 4201791190260119512765097022499965563669830880394500476849917161604304381176617577261158651731938283617284802030128367123892624901842752480473352580239875889 * (1246836433320005580357632 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))) = N3.frac (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273) (4200789845898346479122174314825552777278572460408543493780903776355337426778748365527040555002274498309321312860274176788347308075286678776570464480398409728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4200789845898346479122174314825552777278572460408543493780903776355337426778748365527040555002274498309321312860274176788347308075286678776570464480398409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * (2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 : Int) = (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 1 * 4200789845898346479122174314825552777278572460408543493780903776355337426778748365527040555002274498309321312860274176788347308075286678776570464480398409728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2)))) = N3.frac (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273) (2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G019082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G019082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G019082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133991130083 : Int) * 549755813888 - (566995565041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133991130082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566995565041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133991130082 : Int) = (1 : Int) * 1099511627776 * (566995565041 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) / q11EdgeS000G019082P01LogDown) = N3.frac (1) (1133991130082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13350574055571231791464896904692721341742616436663895946581612342897390974598236585039995259025965618526382257393814952197804282984584 : Int) * 2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 - (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555) * (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) = (24968973207334554934565788283417424384941376936697798622048346472679940714609257220794529337117338591539785204456491914899874304997375915628605731758222792527 : Int) * 432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 * 2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) = N3.frac (24968973207334554934565788283417424384941376936697798622048346472679940714609257220794529337117338591539785204456491914899874304997375915628605731758222792527) (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24968973207334554934565788283417424384941376936697798622048346472679940714609257220794529337117338591539785204456491914899874304997375915628605731758222792527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) * (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Int) = (109290956856146780437777600812059488028755000567076057584490873555981509305180054640523533823547684797141014802858741565733522089952235643250439188905097570504448618129080351 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogK : Rat) * L2.lo)) = N3.frac (109290956856146780437777600812059488028755000567076057584490873555981509305180054640523533823547684797141014802858741565733522089952235643250439188905097570504448618129080351) (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13350574055571231791464896904692721341742616436663895946581612342897390974598236585039995259025965618526382257393814952197804282984584 : Int) * 2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 + (11882365450954027968803696391330634970144613543411746728056218103258392557453964676990835811553261003780964794933096430542548593172273 : Int) * 432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555) * (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) = (24968973207334554934574937704814658986477355782919123210975357825108367759589860508734038299386578144341068148031387925872785647889474399880123494174965442737 : Int) * 432375369495312087798918302051916416753954455947573247920091416820995696027775138631386671323045400302058422784158488982878714613478555 * 2100394922949173239561087157412776388639286230204271746890451888177668713389374182763520277501137249154660656430137088394173654037643339388285232240199204864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) = N3.frac (24968973207334554934574937704814658986477355782919123210975357825108367759589860508734038299386578144341068148031387925872785647889474399880123494174965442737) (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133991130082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24968973207334554934574937704814658986477355782919123210975357825108367759589860508734038299386578144341068148031387925872785647889474399880123494174965442737 : Int) * 1133991130082 + (1 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) * (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) = (24968973208047657554060997778700035523369066773287279703891184944614784139715229136162922009363028174086776069472886593651077607081374707028696041191542958257 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 * 1133991130082 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) / q11EdgeS000G019082P01LogDown)) = N3.frac (24968973208047657554060997778700035523369066773287279703891184944614784139715229136162922009363028174086776069472886593651077607081374707028696041191542958257) (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24968973208047657554060997778700035523369066773287279703891184944614784139715229136162922009363028174086776069472886593651077607081374707028696041191542958257 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640) * (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Int) = (109290956856214787203249298961354672596482063455011440322708712689167099350175517045658230553356063751387049566070208389368651256320262791446049618959028381152315785489858529 : Int) * 808652045335431697231018555603918909626125198628644622552823976948402454654909060363955306837937840924544352725602779031756856804492685664489814412476693872640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) / q11EdgeS000G019082P01LogDown)) + ((q11EdgeS000G019082P01LogK : Rat) * L2.hi)) = N3.frac (109290956856214787203249298961354672596482063455011440322708712689167099350175517045658230553356063751387049566070208389368651256320262791446049618959028381152315785489858529) (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558196694676 : Int) * 77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 ≤ (109290956856146780437777600812059488028755000567076057584490873555981509305180054640523533823547684797141014802858741565733522089952235643250439188905097570504448618129080351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42998300443726705806277549495154189702560852189086067697514378715040600844323338403252064547056544975995936869160875787633584168234091320003421772471561568458960409907429376 rfl
  have hInt114 : (109290956856146780437777600812059488028755000567076057584490873555981509305180054640523533823547684797141014802858741565733522089952235643250439188905097570504448618129080351 : Int) * 1099511627776 < ((1558196694676 : Int)+1) * 77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34120768210851664977625434704743472424564429967728948338788567084634621042779652735583394860553188693718452238123935139925014999064481760487626507526902431541039590092570623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogK : Rat) * L2.lo))) = N3.frac (1558196694676) 1099511627776 := root129_rdn_cert (1558196694676 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558196694678 : Int)-1) * 77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 < (109290956856214787203249298961354672596482063455011440322708712689167099350175517045658230553356063751387049566070208389368651256320262791446049618959028381152315785489858529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40653461192715839612849616475194359976787716435739442271412403595347330560682729192131409686365120598404156325557244069398428595250323446073230575188759895934392760746901503 rfl
  have hInt118 : (109290956856214787203249298961354672596482063455011440322708712689167099350175517045658230553356063751387049566070208389368651256320262791446049618959028381152315785489858529 : Int) * 1099511627776 ≤ (1558196694678 : Int) * 77119068654578370783902984199897662127125282156815016036302945799675221887102991138835459407609733669714389107284810927558599167298573080491048279998464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36465607461862531171053367724703302150337565721075573764890542204327891326420261946704049721244613071310232781727566858160170572048249634417817704809704104065607239253098496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) / q11EdgeS000G019082P01LogDown)) + ((q11EdgeS000G019082P01LogK : Rat) * L2.hi))) = N3.frac (1558196694678) 1099511627776 := root129_rup_cert (1558196694678 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082P01LogPositive.lo = N3.frac (389549173669) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G019082P01LogPositive.hi = N3.frac (779098347339) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558196694676 : Int) * 274877906944 = (389549173669 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogK : Rat) * L2.lo))) = q11EdgeS000G019082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558196694678 : Int) * 549755813888 = (779098347339 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082P01LogY * q11EdgeS000G019082P01LogP6) / ((1 : Rat) - (q11EdgeS000G019082P01LogY ^ 2))))) + ((q11EdgeS000G019082P01LogUp - q11EdgeS000G019082P01LogDown) / q11EdgeS000G019082P01LogDown)) + ((q11EdgeS000G019082P01LogK : Rat) * L2.hi))) = q11EdgeS000G019082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082P01LogValue : QI := ⟨((389549173669 : Rat) / 274877906944), ((779098347339 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P01LogValue_exact : logI q11EdgeS000G019082P01LogArgument = q11EdgeS000G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P01LogArgument q11EdgeS000G019082P01LogK q11EdgeS000G019082P01LogPositive q11EdgeS000G019082P01LogValue q11EdgeS000G019082P01LogK_exact q11EdgeS000G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01LogArgument = N3.frac (100763716515974963811120548236152112100369) (24424987777281993369065522770972506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24424987777281993369065522770972506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24424987777281993369065522770972506249999 rfl
  have hInt7 : (0 : Int) * 24424987777281993369065522770972506250000 < (100763716515974963811120548236152112100369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100763716515974963811120548236152112100368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P01LogPositive.lo = N3.frac (389549173669) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G019082P01LogPositive.hi = N3.frac (779098347339) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G019082P01LogValue.lo = N3.frac (389549173669) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G019082P01LogValue.hi = N3.frac (779098347339) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389549173669 : Int) * 274877906944 = (389549173669 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G019082P01LogPositive.lo = q11EdgeS000G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779098347339 : Int) * 549755813888 = (779098347339 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G019082P01LogPositive.hi = q11EdgeS000G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P01AtanMagnitude : Rat := ((317387890595714461463 : Rat) / 5351954706250000000)
def q11EdgeS000G019082P01AtanReduced : Rat := ((5351954706250000000 : Rat) / 317387890595714461463)
def q11EdgeS000G019082P01AtanRatio : Rat := ((5351954706250000000 : Rat) / 317387890595714461463)
def q11EdgeS000G019082P01AtanDown : Rat := ((18540519677 : Rat) / 1099511627776)
def q11EdgeS000G019082P01AtanUp : Rat := ((9270259839 : Rat) / 549755813888)
def q11EdgeS000G019082P01AtanIndex : Nat := 0
theorem q11EdgeS000G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P01AtanArgument = q11EdgeS000G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P01AtanArgument = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt5 : (0 : Int) * 5351954706250000000 ≤ (317387890595714461463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317387890595714461463 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P01AtanMagnitude = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hInt8 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317387890595714461463 : Int) * 5351954706250000000 = (317387890595714461463 : Int) * 5351954706250000000 := rfl
  have hBridge11 : q11EdgeS000G019082P01AtanArgument = q11EdgeS000G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P01AtanMagnitude = q11EdgeS000G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P01AtanMagnitude = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt5 : (1 : Int) * 5351954706250000000 < (317387890595714461463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312035935889464461462 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5351954706250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5351954706250000000 * (317387890595714461463 : Int) = (5351954706250000000 : Int) * 1 * (317387890595714461463 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P01AtanMagnitude) = N3.frac (5351954706250000000) (317387890595714461463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P01AtanReduced = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hInt14 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5351954706250000000 : Int) * 317387890595714461463 = (5351954706250000000 : Int) * 317387890595714461463 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P01AtanMagnitude) = q11EdgeS000G019082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P01AtanIndex_exact : atIdx q11EdgeS000G019082P01AtanReduced = q11EdgeS000G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P01AtanReduced = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317387890595714461463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317387890595714461462 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5351954706250000000 : Int) * 8 < (1 : Int) * 317387890595714461463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274572252945714461462 rfl
  have hBridge13 : q11EdgeS000G019082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P01AtanIndex]
theorem q11EdgeS000G019082P01AtanRatio_exact : (q11EdgeS000G019082P01AtanReduced - (q11EdgeS000G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P01AtanReduced * ((q11EdgeS000G019082P01AtanIndex : Rat) / 4)) = q11EdgeS000G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P01AtanReduced = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5351954706250000000 : Int) * 1 - (0 : Int) * 317387890595714461463) * (317387890595714461463 : Int) = (5351954706250000000 : Int) * 317387890595714461463 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P01AtanReduced - ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5351954706250000000) (317387890595714461463) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5351954706250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317387890595714461463 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P01AtanReduced * ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P01AtanReduced * ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5351954706250000000 : Int) * 1 * (317387890595714461463 : Int) = (5351954706250000000 : Int) * 317387890595714461463 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P01AtanReduced - ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P01AtanReduced * ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5351954706250000000) (317387890595714461463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P01AtanRatio = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hInt35 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317387890595714461463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5351954706250000000 : Int) * 317387890595714461463 = (5351954706250000000 : Int) * 317387890595714461463 := rfl
  have hBridge38 : ((q11EdgeS000G019082P01AtanReduced - ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P01AtanReduced * ((q11EdgeS000G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P01AtanDown_exact : rdn q11EdgeS000G019082P01AtanRatio = q11EdgeS000G019082P01AtanDown := by
  have hBridge1 : q11EdgeS000G019082P01AtanRatio = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hInt2 : 0 < (317387890595714461463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18540519677 : Int) * 317387890595714461463 ≤ (5351954706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20994196171790292549 rfl
  have hInt4 : (5351954706250000000 : Int) * 1099511627776 < ((18540519677 : Int)+1) * 317387890595714461463 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296393694423924168913 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P01AtanRatio) = N3.frac (18540519677) 1099511627776 := root129_rdn_cert (18540519677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18540519677 : Int) * 1099511627776 = (18540519677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P01AtanRatio) = q11EdgeS000G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P01AtanUp_exact : rup q11EdgeS000G019082P01AtanRatio = q11EdgeS000G019082P01AtanUp := by
  have hBridge1 : q11EdgeS000G019082P01AtanRatio = N3.frac (5351954706250000000) (317387890595714461463) := rfl
  have hInt2 : 0 < (317387890595714461463 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18540519678 : Int)-1) * 317387890595714461463 < (5351954706250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20994196171790292548 rfl
  have hInt4 : (5351954706250000000 : Int) * 1099511627776 ≤ (18540519678 : Int) * 317387890595714461463 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296393694423924168914 rfl
  have hBridge5 : (rup q11EdgeS000G019082P01AtanRatio) = N3.frac (18540519678) 1099511627776 := root129_rup_cert (18540519678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P01AtanUp = N3.frac (9270259839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18540519678 : Int) * 549755813888 = (9270259839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P01AtanRatio) = q11EdgeS000G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P01AtanH0 : Rat := ((8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G019082P01AtanH1 : Rat := ((2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G019082P01AtanH2 : Rat := ((1224176386609468777031960460296899106131350010282028406286958164283191772413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G019082P01AtanH3 : Rat := ((144656670703869077799274847119069682158821998985199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G019082P01AtanH4 : Rat := ((13295090257931881904108975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P01AtanP1 : Rat := ((343750869893224184329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P01AtanP2 : Rat := ((118164660552348340947669307272207369180241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P01AtanP3 : Rat := ((40619204855507294729854117347907610565757556686792740608643289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P01AtanP4 : Rat := ((13962887003451708124379532720154560836939765916851941196641144962002017824344818081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P01AtanP5 : Rat := ((4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P01AtanP6 : Rat := ((1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P01AtanH6_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 6 0 = q11EdgeS000G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P01AtanH5_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 5 1 = q11EdgeS000G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-343750869893224184329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH6)) = q11EdgeS000G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 5 0 q11EdgeS000G019082P01AtanH6 q11EdgeS000G019082P01AtanH5 q11EdgeS000G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_453e5e6baf790e4c : q11EdgeS000G019082P01AtanH4 = N3.frac (13295090257931881904108975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanH4_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 4 2 = q11EdgeS000G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH4 = N3.frac (13295090257931881904108975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_453e5e6baf790e4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-343750869893224184329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-343750869893224184329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH5) = N3.frac (-343750869893224184329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-343750869893224184329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295090257931881904108975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH5)) = N3.frac (13295090257931881904108975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295090257931881904108975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295090257931881904108975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH5)) = q11EdgeS000G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 4 1 q11EdgeS000G019082P01AtanH5 q11EdgeS000G019082P01AtanH4 q11EdgeS000G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_738702e7172039f7 : q11EdgeS000G019082P01AtanH3 = N3.frac (144656670703869077799274847119069682158821998985199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanH3_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 3 3 = q11EdgeS000G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH3 = N3.frac (144656670703869077799274847119069682158821998985199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_738702e7172039f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH4 = N3.frac (13295090257931881904108975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_453e5e6baf790e4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-343750869893224184329 : Int) * (13295090257931881904108975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4570198841473014698564474263190969587903252775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH4) = N3.frac (-4570198841473014698564474263190969587903252775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4570198841473014698564474263190969587903252775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144656670703869077799274847119069682158821998985199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH4)) = N3.frac (144656670703869077799274847119069682158821998985199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144656670703869077799274847119069682158821998985199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144656670703869077799274847119069682158821998985199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH4)) = q11EdgeS000G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 3 2 q11EdgeS000G019082P01AtanH4 q11EdgeS000G019082P01AtanH3 q11EdgeS000G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5dd9965d54e29277 : q11EdgeS000G019082P01AtanH2 = N3.frac (1224176386609468777031960460296899106131350010282028406286958164283191772413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanH2_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 2 4 = q11EdgeS000G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH2 = N3.frac (1224176386609468777031960460296899106131350010282028406286958164283191772413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dd9965d54e29277
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH3 = N3.frac (144656670703869077799274847119069682158821998985199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_738702e7172039f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-343750869893224184329 : Int) * (144656670703869077799274847119069682158821998985199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-49725856390312673852941543588685067419266050555106338262986642518746471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH3) = N3.frac (-49725856390312673852941543588685067419266050555106338262986642518746471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-49725856390312673852941543588685067419266050555106338262986642518746471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224176386609468777031960460296899106131350010282028406286958164283191772413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH3)) = N3.frac (1224176386609468777031960460296899106131350010282028406286958164283191772413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224176386609468777031960460296899106131350010282028406286958164283191772413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224176386609468777031960460296899106131350010282028406286958164283191772413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH3)) = q11EdgeS000G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 2 3 q11EdgeS000G019082P01AtanH3 q11EdgeS000G019082P01AtanH2 q11EdgeS000G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6ace3d9d0d5f2a9 : q11EdgeS000G019082P01AtanH1 = N3.frac (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanH1_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 1 5 = q11EdgeS000G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH1 = N3.frac (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6ace3d9d0d5f2a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH2 = N3.frac (1224176386609468777031960460296899106131350010282028406286958164283191772413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dd9965d54e29277
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-343750869893224184329 : Int) * (1224176386609468777031960460296899106131350010282028406286958164283191772413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-420811697799748810137168955233065117450451887419790515413597518792267955663020128775285729115877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH2) = N3.frac (-420811697799748810137168955233065117450451887419790515413597518792267955663020128775285729115877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-420811697799748810137168955233065117450451887419790515413597518792267955663020128775285729115877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH2)) = N3.frac (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH2)) = q11EdgeS000G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 1 4 q11EdgeS000G019082P01AtanH2 q11EdgeS000G019082P01AtanH1 q11EdgeS000G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_586638badcbd7c2a : q11EdgeS000G019082P01AtanH0 = N3.frac (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanH0_exact : hsum (-q11EdgeS000G019082P01AtanDown ^ 2) 0 6 = q11EdgeS000G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge8 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (-343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P01AtanH0 = N3.frac (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_586638badcbd7c2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P01AtanH1 = N3.frac (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6ace3d9d0d5f2a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-343750869893224184329 : Int) * (2466644214790851396356112901670599627248673271434514158773419459515871515320976815147745924682629403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-847911094551444087533682159253019803025562249642214743995684838518880348536172965638034767334727971683776723689667225587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH1) = N3.frac (-847911094551444087533682159253019803025562249642214743995684838518880348536172965638034767334727971683776723689667225587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-847911094551444087533682159253019803025562249642214743995684838518880348536172965638034767334727971683776723689667225587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH1)) = N3.frac (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P01AtanDown ^ 2)) * q11EdgeS000G019082P01AtanH1)) = q11EdgeS000G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P01AtanDown ^ 2) 0 5 q11EdgeS000G019082P01AtanH1 q11EdgeS000G019082P01AtanH0 q11EdgeS000G019082P01AtanH1_exact hBridge33
theorem q11EdgeS000G019082P01AtanP0_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cd4cb95ccf40a16 : q11EdgeS000G019082P01AtanP1 = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP1_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP1 = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cd4cb95ccf40a16
  have hBridge2 : q11EdgeS000G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP0 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343750869893224184329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (343750869893224184329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP0 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 0 q11EdgeS000G019082P01AtanP0 q11EdgeS000G019082P01AtanP1 q11EdgeS000G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_918468bd6141702c : q11EdgeS000G019082P01AtanP2 = N3.frac (118164660552348340947669307272207369180241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP2_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP2 = N3.frac (118164660552348340947669307272207369180241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_918468bd6141702c
  have hBridge2 : q11EdgeS000G019082P01AtanP1 = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cd4cb95ccf40a16
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343750869893224184329 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (118164660552348340947669307272207369180241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP1 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (118164660552348340947669307272207369180241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118164660552348340947669307272207369180241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (118164660552348340947669307272207369180241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP1 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 1 q11EdgeS000G019082P01AtanP1 q11EdgeS000G019082P01AtanP2 q11EdgeS000G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_600721246882cddf : q11EdgeS000G019082P01AtanP3 = N3.frac (40619204855507294729854117347907610565757556686792740608643289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP3_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP3 = N3.frac (40619204855507294729854117347907610565757556686792740608643289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_600721246882cddf
  have hBridge2 : q11EdgeS000G019082P01AtanP2 = N3.frac (118164660552348340947669307272207369180241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_918468bd6141702c
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118164660552348340947669307272207369180241 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (40619204855507294729854117347907610565757556686792740608643289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP2 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (40619204855507294729854117347907610565757556686792740608643289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40619204855507294729854117347907610565757556686792740608643289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (40619204855507294729854117347907610565757556686792740608643289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP2 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 2 q11EdgeS000G019082P01AtanP2 q11EdgeS000G019082P01AtanP3 q11EdgeS000G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2abf60c0e9385d7 : q11EdgeS000G019082P01AtanP4 = N3.frac (13962887003451708124379532720154560836939765916851941196641144962002017824344818081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP4_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP4 = N3.frac (13962887003451708124379532720154560836939765916851941196641144962002017824344818081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2abf60c0e9385d7
  have hBridge2 : q11EdgeS000G019082P01AtanP3 = N3.frac (40619204855507294729854117347907610565757556686792740608643289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_600721246882cddf
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40619204855507294729854117347907610565757556686792740608643289 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13962887003451708124379532720154560836939765916851941196641144962002017824344818081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP3 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (13962887003451708124379532720154560836939765916851941196641144962002017824344818081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13962887003451708124379532720154560836939765916851941196641144962002017824344818081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13962887003451708124379532720154560836939765916851941196641144962002017824344818081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP3 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 3 q11EdgeS000G019082P01AtanP3 q11EdgeS000G019082P01AtanP4 q11EdgeS000G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_82933fb6e149e42e : q11EdgeS000G019082P01AtanP5 = N3.frac (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP5_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP5 = N3.frac (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82933fb6e149e42e
  have hBridge2 : q11EdgeS000G019082P01AtanP4 = N3.frac (13962887003451708124379532720154560836939765916851941196641144962002017824344818081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2abf60c0e9385d7
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13962887003451708124379532720154560836939765916851941196641144962002017824344818081 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP4 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP4 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 4 q11EdgeS000G019082P01AtanP4 q11EdgeS000G019082P01AtanP5 q11EdgeS000G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb77efd0fc4460dd : q11EdgeS000G019082P01AtanP6 = N3.frac (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanP6_exact : (q11EdgeS000G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P01AtanP6 = N3.frac (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb77efd0fc4460dd
  have hBridge2 : q11EdgeS000G019082P01AtanP5 = N3.frac (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82933fb6e149e42e
  have hBridge3 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18540519677 : Int) * (18540519677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (343750869893224184329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P01AtanDown ^ 2) = (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanDown) := pow_two q11EdgeS000G019082P01AtanDown
  have hBridge10 : (q11EdgeS000G019082P01AtanDown ^ 2) = N3.frac (343750869893224184329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4799754553657319021825971455307754695193636056959166514266563472673224510076920640993181718239116052649 : Int) * (343750869893224184329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P01AtanP5 * (q11EdgeS000G019082P01AtanDown ^ 2)) = N3.frac (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P01AtanP5 * (q11EdgeS000G019082P01AtanDown ^ 2)) = q11EdgeS000G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P01AtanDown ^ 2) 5 q11EdgeS000G019082P01AtanP5 q11EdgeS000G019082P01AtanP6 q11EdgeS000G019082P01AtanP5_exact hBridge19
def q11EdgeS000G019082P01AtanSeries : QI := ⟨((2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Rat) / (45045 * 2 ^ 520)), ((2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P01AtanShifted : QI := ⟨((2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Rat) / (45045 * 2 ^ 520)), ((2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082P01AtanPositive : QI := ⟨((4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G019082P01AtanValue : QI := ⟨((213571257937 : Rat) / 137438953472), ((854285031749 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3642935e0d8ff66f : q11EdgeS000G019082P01AtanSeries.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7eba5eb47ac3cd94 : q11EdgeS000G019082P01AtanSeries.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanSeries_exact : atser q11EdgeS000G019082P01AtanRatio = q11EdgeS000G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P01AtanRatio q11EdgeS000G019082P01AtanDown q11EdgeS000G019082P01AtanUp q11EdgeS000G019082P01AtanH0 q11EdgeS000G019082P01AtanP6 q11EdgeS000G019082P01AtanSeries
    q11EdgeS000G019082P01AtanDown_exact q11EdgeS000G019082P01AtanUp_exact q11EdgeS000G019082P01AtanH0_exact q11EdgeS000G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01AtanDown = N3.frac (18540519677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P01AtanUp = N3.frac (9270259839) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P01AtanH0 = N3.frac (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_586638badcbd7c2a
  have hBridge7 : q11EdgeS000G019082P01AtanP6 = N3.frac (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb77efd0fc4460dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18540519677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18540519677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18540519677 : Int) * (8946647916476586819070226248831183124749405009903617257214238985574825129939818566426083114348342857953720714161880397322253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (165875501738625210428770368611296448975606689280160395630857368116630564477483287956632725547612891790233374856280836069873809856472281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) = N3.frac (165875501738625210428770368611296448975606689280160395630857368116630564477483287956632725547612891790233374856280836069873809856472281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18540519677 : Int) * (1649919803093667388132869901582674840266948783132202570483867385140519977927487371357191319318807873614552640290373244737521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) = N3.frac (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat)) = N3.frac (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((165875501738625210428770368611296448975606689280160395630857368116630564477483287956632725547612891790233374856280836069873809856472281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) - ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat))) = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((165875501738625210428770368611296448975606689280160395630857368116630564477483287956632725547612891790233374856280836069873809856472281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30590370574730105683770670700774636318262195846413807450406122665256348060776185287817011851283947616933142340855968137730344800700717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2606905299613619279460130241969933602036137722809626899255209912523952096791288799424267822927609650263977703974704645459698187040373370267343756908425253581333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) + ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat))) = N3.frac (2606905299613619279460130241969933602036137722809626899255209912523952096791288799424267822927609650263977703974704645459698187040373370267343756908425253581333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9270259839 : Int) * 1099511627776 - (18540519677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P01AtanUp - q11EdgeS000G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2606905299613619279460130241969933602036137722809626899255209912523952096791288799424267822927609650263977703974704645459698187040373370267343756908425253581333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) + ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P01AtanUp - q11EdgeS000G019082P01AtanDown)) = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P01AtanSeries.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3642935e0d8ff66f
  have hBridge52 : q11EdgeS000G019082P01AtanSeries.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eba5eb47ac3cd94
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) - ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat))) = q11EdgeS000G019082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanH0) + ((q11EdgeS000G019082P01AtanDown * q11EdgeS000G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P01AtanUp - q11EdgeS000G019082P01AtanDown)) = q11EdgeS000G019082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f77f63e1ae13f1a9 : q11EdgeS000G019082P01AtanShifted.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40a7ff898f19e08a : q11EdgeS000G019082P01AtanShifted.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanShifted_exact : atanS q11EdgeS000G019082P01AtanReduced = q11EdgeS000G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P01AtanReduced q11EdgeS000G019082P01AtanRatio q11EdgeS000G019082P01AtanIndex q11EdgeS000G019082P01AtanSeries q11EdgeS000G019082P01AtanShifted
    q11EdgeS000G019082P01AtanIndex_exact q11EdgeS000G019082P01AtanRatio_exact q11EdgeS000G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01AtanSeries.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3642935e0d8ff66f
  have hBridge5 : q11EdgeS000G019082P01AtanSeries.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7eba5eb47ac3cd94
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P01AtanSeries.lo) = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P01AtanSeries.hi) = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P01AtanShifted.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77f63e1ae13f1a9
  have hBridge17 : q11EdgeS000G019082P01AtanShifted.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40a7ff898f19e08a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P01AtanSeries.lo) = q11EdgeS000G019082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P01AtanSeries.hi) = q11EdgeS000G019082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0a97e4ce6fc0ae40 : q11EdgeS000G019082P01AtanPositive.lo = N3.frac (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eeb51a9bf7b61657 : q11EdgeS000G019082P01AtanPositive.hi = N3.frac (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P01AtanPositive_exact : atanP q11EdgeS000G019082P01AtanMagnitude = q11EdgeS000G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P01AtanMagnitude q11EdgeS000G019082P01AtanReduced q11EdgeS000G019082P01AtanShifted q11EdgeS000G019082P01AtanPositive
    q11EdgeS000G019082P01AtanReduced_exact q11EdgeS000G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01AtanMagnitude = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt7 : (1 : Int) * 5351954706250000000 < (317387890595714461463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312035935889464461462 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P01AtanShifted.lo = N3.frac (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f77f63e1ae13f1a9
  have hBridge24 : q11EdgeS000G019082P01AtanShifted.hi = N3.frac (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40a7ff898f19e08a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2606905299754238442909114112032517649252170899052072502591553538014402822037613669399404165285928838676472699815599049572061948368698824331817297720047094559253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P01AtanShifted.hi) = N3.frac (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2606905299613619279459918250701850722403749192061670531025524355506736449105657484994197596435548471299933132082575247702712840363951238408149285618956397612523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P01AtanShifted.lo) = N3.frac (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P01AtanPositive.lo = N3.frac (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a97e4ce6fc0ae40
  have hBridge46 : q11EdgeS000G019082P01AtanPositive.hi = N3.frac (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb51a9bf7b61657
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P01AtanShifted.hi) = q11EdgeS000G019082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P01AtanShifted.lo) = q11EdgeS000G019082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P01AtanValue_exact : atanI q11EdgeS000G019082P01AtanArgument = q11EdgeS000G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P01AtanArgument q11EdgeS000G019082P01AtanMagnitude q11EdgeS000G019082P01AtanPositive q11EdgeS000G019082P01AtanValue
    q11EdgeS000G019082P01AtanMagnitude_exact q11EdgeS000G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01AtanArgument = N3.frac (317387890595714461463) (5351954706250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5351954706250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351954706249999999 rfl
  have hInt7 : (0 : Int) * 5351954706250000000 ≤ (317387890595714461463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317387890595714461463 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P01AtanPositive.lo = N3.frac (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a97e4ce6fc0ae40
  have hBridge10 : q11EdgeS000G019082P01AtanPositive.hi = N3.frac (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eeb51a9bf7b61657
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708570063496 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1739139129335136629479637782256268686343181641483007472565766472356732643252929447243378272800724693123623598886125214414986335056013525406087027295055919040112748749737951232 rfl
  have hInt13 : (4582551823098520314131245449205271966447452517012839617176930215296101746151469488743931040513375128861398004439537983201426375387770492408832076079224287836889942778216311807 : Int) * 1099511627776 < ((1708570063496 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1209858469318497581215244815615715389888791177797189596279730721161074293928041859250959753375682362053610214844393653557217491366174625195656643210212919359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P01AtanPositive.lo) = N3.frac (1708570063496) 1099511627776 := root129_rdn_cert (1708570063496 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708570063498 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1739139145551868158613925739220553972991767803562063260776231551150786247913453709233942818150459729894834199360153545505462499449740871500188187981385295545878453218101428223 rfl
  have hInt17 : (4582551823101202411837511049177655946499958410924715444303352782000757476462813448565684324025314156829732036789448945362332783485444303826399775739996779053512743467168437249 : Int) * 1099511627776 ≤ (1708570063498 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1209858453101766052080956858651430103240205015718133808069265642367020689267517597260395208025947325282399614370365322466741326972447279101555482523883542854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G019082P01AtanPositive.hi) = N3.frac (1708570063498) 1099511627776 := root129_rup_cert (1708570063498 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P01AtanValue.lo = N3.frac (213571257937) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G019082P01AtanValue.hi = N3.frac (854285031749) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708570063496 : Int) * 137438953472 = (213571257937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P01AtanPositive.lo) = q11EdgeS000G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708570063498 : Int) * 549755813888 = (854285031749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P01AtanPositive.hi) = q11EdgeS000G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P01 : EV := ⟨⟨((-592194587343 : Rat) / 1099511627776), ((-148048646835 : Rat) / 274877906944)⟩, ⟨((389549173669 : Rat) / 549755813888), ((779098347339 : Rat) / 1099511627776)⟩, ⟨((213571257937 : Rat) / 137438953472), ((854285031749 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G019082P01AtU_exact : edge q11EdgeS000G019082P01U q11EdgeS000G019082Y = q11EdgeS000G019082P01 := by
  refine q11Edge082_exact q11EdgeS000G019082P01U q11EdgeS000G019082Y q11EdgeS000G019082P01LogArgument q11EdgeS000G019082P01AtanArgument q11EdgeS000G019082P01LogValue q11EdgeS000G019082P01AtanValue q11EdgeS000G019082P01
    q11EdgeS000G019082P01LogArgument_exact q11EdgeS000G019082P01AtanArgument_exact q11EdgeS000G019082P01LogValue_exact q11EdgeS000G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P01U = N3.frac (317387890595714461463) (156284956976933622500) := rfl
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
  have hInt18 : (0 : Int) * 156284956976933622500 ≤ (317387890595714461463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317387890595714461463 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P01LogValue.lo = N3.frac (389549173669) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G019082P01LogValue.hi = N3.frac (779098347339) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389549173669 : Int) * (549755813888 : Int) = (389549173669 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) = N3.frac (389549173669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779098347339 : Int) * (1099511627776 : Int) = (779098347339 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) = N3.frac (779098347339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P01AtanValue.lo = N3.frac (213571257937) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G019082P01AtanValue.hi = N3.frac (854285031749) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389549173669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160206640219 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160206640219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317387890595714461463 : Int) * (-160206640219 : Int) * (85918563721305207680039649280000 : Int) = (-50847647598534960310858181380397 : Int) * 156284956976933622500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-50847647598534960310858181380397) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (213571257937 : Int) * (268495511629078774000123904 : Int) = (14287796237945747700078125 : Int) * 62513982790773449 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.lo) = N3.frac (14287796237945747700078125) (268495511629078774000123904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268495511629078774000123904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-50847647598534960310858181380397 : Int) * 268495511629078774000123904 + (14287796237945747700078125 : Int) * 85918563721305207680039649280000) * (85918563721305207680039649280000 : Int) = (-46275552802392321046833181380397 : Int) * 85918563721305207680039649280000 * 268495511629078774000123904 := rfl
  have hBridge57 : ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.lo)) = N3.frac (-46275552802392321046833181380397) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779098347339 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320413280437 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320413280437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156284956976933622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317387890595714461463 : Int) * (-320413280437 : Int) * (171837127442610415360079298560000 : Int) = (-101695295196752532731120648299331 : Int) * 156284956976933622500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-101695295196752532731120648299331) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (854285031749 : Int) * (1073982046516315096000495616 : Int) = (57151184951849890234140625 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.hi) = N3.frac (57151184951849890234140625) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101695295196752532731120648299331 : Int) * 1073982046516315096000495616 + (57151184951849890234140625 : Int) * 171837127442610415360079298560000) * (171837127442610415360079298560000 : Int) = (-92551105604456550293658148299331 : Int) * 171837127442610415360079298560000 * 1073982046516315096000495616 := rfl
  have hBridge77 : ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.hi)) = N3.frac (-92551105604456550293658148299331) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85918563721305207680039649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-592194587343 : Int) * 85918563721305207680039649280000 ≤ (-46275552802392321046833181380397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48968538271658893759086935932928 rfl
  have hInt80 : (-46275552802392321046833181380397 : Int) * 1099511627776 < ((-592194587343 : Int)+1) * 85918563721305207680039649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36950025449646313920952713347071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.lo))) = N3.frac (-592194587343) 1099511627776 := root129_rdn_cert (-592194587343 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171837127442610415360079298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-592194587340 : Int)-1) * 171837127442610415360079298560000 < (-92551105604456550293658148299331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115003570745086689492501627142143 rfl
  have hInt84 : (-92551105604456550293658148299331 : Int) * 1099511627776 ≤ (-592194587340 : Int) * 171837127442610415360079298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56833556697523725867577671417856 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.hi))) = N3.frac (-592194587340) 1099511627776 := root129_rup_cert (-592194587340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P01.g.lo = N3.frac (-592194587343) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-592194587343 : Int) * 1099511627776 = (-592194587343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.lo))) = q11EdgeS000G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P01.g.hi = N3.frac (-148048646835) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-592194587340 : Int) * 274877906944 = (-148048646835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P01AtanValue.hi))) = q11EdgeS000G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P01.l.lo = N3.frac (389549173669) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389549173669 : Int) * 549755813888 = (389549173669 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.lo) = q11EdgeS000G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P01.l.hi = N3.frac (779098347339) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779098347339 : Int) * 1099511627776 = (779098347339 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P01LogValue.hi) = q11EdgeS000G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P01.a.lo = N3.frac (213571257937) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213571257937 : Int) * 137438953472 = (213571257937 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G019082P01AtanValue.lo = q11EdgeS000G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P01.a.hi = N3.frac (854285031749) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854285031749 : Int) * 549755813888 = (854285031749 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G019082P01AtanValue.hi = q11EdgeS000G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P01_exact : edge (q11EdgeS000G019082X - pinnedEdge 1) q11EdgeS000G019082Y = q11EdgeS000G019082P01 := by
  rw [q11EdgeS000G019082P01U_exact]
  exact q11EdgeS000G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
