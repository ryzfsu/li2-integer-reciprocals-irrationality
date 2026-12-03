/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G031.Coordinates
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
def q11EdgeS004G031082P06U : Rat := ((5436914341659235725801 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082P06LogArgument : Rat := ((65922360202014067419871092966454371257091601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082P06AtanArgument : Rat := ((5436914341659235725801 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082P06U_exact : q11EdgeS004G031082X - pinnedEdge 6 = q11EdgeS004G031082P06U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (32 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (5436914341659235725801 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 6) = N3.frac (5436914341659235725801) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P06U = N3.frac (5436914341659235725801) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5436914341659235725801 : Int) * 6386789826413462245000 = (5436914341659235725801 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 6) = q11EdgeS004G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P06LogArgument_exact : q11EdgeS004G031082P06U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P06LogArgument := by
  have hBridge1 : q11EdgeS004G031082P06U = N3.frac (5436914341659235725801) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5436914341659235725801 : Int) * (5436914341659235725801 : Int) * (40791084286778503195773189768040440025000000 : Int) = (29560037558539880624848592966454371257091601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082P06U * q11EdgeS004G031082P06U) = N3.frac (29560037558539880624848592966454371257091601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06U ^ 2) = (q11EdgeS004G031082P06U * q11EdgeS004G031082P06U) := pow_two q11EdgeS004G031082P06U
  have hBridge8 : (q11EdgeS004G031082P06U ^ 2) = N3.frac (29560037558539880624848592966454371257091601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((29560037558539880624848592966454371257091601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P06U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P06LogArgument = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 = (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P06U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P06AtanArgument_exact : q11EdgeS004G031082P06U / q11EdgeS004G031082Y = q11EdgeS004G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P06U = N3.frac (5436914341659235725801) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5436914341659235725801 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (5436914341659235725801 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P06U / q11EdgeS004G031082Y) = N3.frac (5436914341659235725801) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P06AtanArgument = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5436914341659235725801 : Int) * 6030117962650000000000 = (5436914341659235725801 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P06U / q11EdgeS004G031082Y) = q11EdgeS004G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P06LogK : Int := 1
def q11EdgeS004G031082P06LogDown : Rat := ((888458873303 : Rat) / 1099511627776)
def q11EdgeS004G031082P06LogUp : Rat := ((111057359163 : Rat) / 137438953472)
def q11EdgeS004G031082P06LogY : Rat := ((-211052754473 : Rat) / 1987970501079)
theorem q11EdgeS004G031082P06LogK_exact : logRed q11EdgeS004G031082P06LogArgument = q11EdgeS004G031082P06LogK := by
  have hBridge1 : q11EdgeS004G031082P06LogArgument = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4418999950540919420986959697416055162531599 : Int) * 65922360202014067419871092966454371257091601 + (7141533782828680649345264840199951685279720 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P06LogArgument.num = (65922360202014067419871092966454371257091601 : Int) ∧ q11EdgeS004G031082P06LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-4418999950540919420986959697416055162531599) (7141533782828680649345264840199951685279720) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 65922360202014067419871092966454371257091601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (65922360202014067419871092966454371257091601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 65922360202014067419871092966454371257091601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (81582168573557006391546379536080880050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65922360202014067419871092966454371257091601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P06LogArgument / pow2z (1 : Int)) = N3.frac (65922360202014067419871092966454371257091601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (81582168573557006391546379536080880050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81582168573557006391546379536080880049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (65922360202014067419871092966454371257091601 : Int) * 3 ≤ (4 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128561593688185823306572239244960406428725197 rfl
  have hBridge42 : (q11EdgeS004G031082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (81582168573557006391546379536080880050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81582168573557006391546379536080880049999999 rfl
  have hInt45 : (2 : Int) * 81582168573557006391546379536080880050000000 ≤ (65922360202014067419871092966454371257091601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34602743458928189476520519827201353671274803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65922360202014067419871092966454371257091601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G031082P06LogDown_exact : rdn (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK) = q11EdgeS004G031082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogArgument = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81582168573557006391546379536080880050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65922360202014067419871092966454371257091601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK) = N3.frac (65922360202014067419871092966454371257091601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81582168573557006391546379536080880050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (888458873303 : Int) * 81582168573557006391546379536080880050000000 ≤ (65922360202014067419871092966454371257091601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74414884798207849139235778611723293897909376 rfl
  have hInt18 : (65922360202014067419871092966454371257091601 : Int) * 1099511627776 < ((888458873303 : Int)+1) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7167283775349157252310600924357586152090623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK)) = N3.frac (888458873303) 1099511627776 := root129_rdn_cert (888458873303 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P06LogDown = N3.frac (888458873303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (888458873303 : Int) * 1099511627776 = (888458873303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK)) = q11EdgeS004G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P06LogUp_exact : rup (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK) = q11EdgeS004G031082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogArgument = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81582168573557006391546379536080880050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65922360202014067419871092966454371257091601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (65922360202014067419871092966454371257091601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK) = N3.frac (65922360202014067419871092966454371257091601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81582168573557006391546379536080880050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((888458873304 : Int)-1) * 81582168573557006391546379536080880050000000 < (65922360202014067419871092966454371257091601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74414884798207849139235778611723293897909375 rfl
  have hInt18 : (65922360202014067419871092966454371257091601 : Int) * 1099511627776 ≤ (888458873304 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7167283775349157252310600924357586152090624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK)) = N3.frac (888458873304) 1099511627776 := root129_rup_cert (888458873304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P06LogUp = N3.frac (111057359163) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (888458873304 : Int) * 137438953472 = (111057359163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P06LogArgument / pow2z q11EdgeS004G031082P06LogK)) = q11EdgeS004G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P06LogY_exact : logCoordinate q11EdgeS004G031082P06LogDown = q11EdgeS004G031082P06LogY := by
  have hBridge1 : q11EdgeS004G031082P06LogDown = N3.frac (888458873303) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((888458873303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-211052754473 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P06LogDown - (1 : Rat)) = N3.frac (-211052754473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((888458873303 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1987970501079 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P06LogDown + (1 : Rat)) = N3.frac (1987970501079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-211052754473 : Int) * 1099511627776 * (1987970501079 : Int) = (-211052754473 : Int) * 1099511627776 * (1987970501079 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P06LogDown - (1 : Rat)) / (q11EdgeS004G031082P06LogDown + (1 : Rat))) = N3.frac (-211052754473) (1987970501079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P06LogDown = ((q11EdgeS004G031082P06LogDown - (1 : Rat)) / (q11EdgeS004G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P06LogDown = N3.frac (-211052754473) (1987970501079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt23 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-211052754473 : Int) * 1987970501079 = (-211052754473 : Int) * 1987970501079 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P06LogDown = q11EdgeS004G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P06LogH0 : Rat := ((33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692 : Rat) / 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035)
def q11EdgeS004G031082P06LogH1 : Rat := ((2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433 : Rat) / 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635)
def q11EdgeS004G031082P06LogH2 : Rat := ((435582796582812774024887870237760108878740851514773461958776883611987152672 : Rat) / 2160367617073225792932994824063627939428348325790854624224630318185624733235)
def q11EdgeS004G031082P06LogH3 : Rat := ((15756694776298819798268464845399519074690955764645 : Rat) / 109329605990727694469488972303227438640435985742567)
def q11EdgeS004G031082P06LogH4 : Rat := ((443163466982817752882588 : Rat) / 3952026713160290340164241)
def q11EdgeS004G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P06LogP1 : Rat := ((44543265170640421507729 : Rat) / 3952026713160290340164241)
def q11EdgeS004G031082P06LogP2 : Rat := ((1984102472061988058979098242705421885606737441 : Rat) / 15618515141532527781355567471889634091490855106081)
def q11EdgeS004G031082P06LogP3 : Rat := ((88378402538780312685126347004589213520392532833013530925925855181489 : Rat) / 61724789059235022655228423544675083983667095022595846406418009091017849521)
def q11EdgeS004G031082P06LogP4 : Rat := ((3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481 : Rat) / 243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561)
def q11EdgeS004G031082P06LogP5 : Rat := ((175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649 : Rat) / 964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201)
def q11EdgeS004G031082P06LogP6 : Rat := ((7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121 : Rat) / 3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441)
theorem q11EdgeS004G031082P06LogH6_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 6 0 = q11EdgeS004G031082P06LogH6 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P06LogH5_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 5 1 = q11EdgeS004G031082P06LogH5 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3952026713160290340164241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH6)) = q11EdgeS004G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 5 0 q11EdgeS004G031082P06LogH6 q11EdgeS004G031082P06LogH5 q11EdgeS004G031082P06LogH6_exact hBridge32
theorem q11EdgeS004G031082P06LogH4_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 4 2 = q11EdgeS004G031082P06LogH4 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH4 = N3.frac (443163466982817752882588) (3952026713160290340164241) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (1 : Int) * (3952026713160290340164241 : Int) = (4049387742785492864339 : Int) * 3952026713160290340164241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH5) = N3.frac (4049387742785492864339) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3952026713160290340164241 + (4049387742785492864339 : Int) * 9) * (3952026713160290340164241 : Int) = (443163466982817752882588 : Int) * 9 * 3952026713160290340164241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH5)) = N3.frac (443163466982817752882588) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (443163466982817752882588 : Int) * 3952026713160290340164241 = (443163466982817752882588 : Int) * 3952026713160290340164241 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH5)) = q11EdgeS004G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 4 1 q11EdgeS004G031082P06LogH5 q11EdgeS004G031082P06LogH4 q11EdgeS004G031082P06LogH5_exact hBridge32
theorem q11EdgeS004G031082P06LogH3_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 3 3 = q11EdgeS004G031082P06LogH3 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH3 = N3.frac (15756694776298819798268464845399519074690955764645) (109329605990727694469488972303227438640435985742567) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH4 = N3.frac (443163466982817752882588) (3952026713160290340164241) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (443163466982817752882588 : Int) * (15618515141532527781355567471889634091490855106081 : Int) = (19739947823756002416128196215697854742871522652 : Int) * 3952026713160290340164241 * 3952026713160290340164241 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH4) = N3.frac (19739947823756002416128196215697854742871522652) (15618515141532527781355567471889634091490855106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109329605990727694469488972303227438640435985742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15618515141532527781355567471889634091490855106081 + (19739947823756002416128196215697854742871522652 : Int) * 7) * (109329605990727694469488972303227438640435985742567 : Int) = (15756694776298819798268464845399519074690955764645 : Int) * 7 * 15618515141532527781355567471889634091490855106081 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH4)) = N3.frac (15756694776298819798268464845399519074690955764645) (109329605990727694469488972303227438640435985742567) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109329605990727694469488972303227438640435985742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109329605990727694469488972303227438640435985742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15756694776298819798268464845399519074690955764645 : Int) * 109329605990727694469488972303227438640435985742567 = (15756694776298819798268464845399519074690955764645 : Int) * 109329605990727694469488972303227438640435985742567 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH4)) = q11EdgeS004G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 3 2 q11EdgeS004G031082P06LogH4 q11EdgeS004G031082P06LogH3 q11EdgeS004G031082P06LogH4_exact hBridge32
theorem q11EdgeS004G031082P06LogH2_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 2 4 = q11EdgeS004G031082P06LogH2 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH2 = N3.frac (435582796582812774024887870237760108878740851514773461958776883611987152672) (2160367617073225792932994824063627939428348325790854624224630318185624733235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH3 = N3.frac (15756694776298819798268464845399519074690955764645) (109329605990727694469488972303227438640435985742567) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109329605990727694469488972303227438640435985742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432073523414645158586598964812725587885669665158170924844926063637124946647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (15756694776298819798268464845399519074690955764645 : Int) * (432073523414645158586598964812725587885669665158170924844926063637124946647 : Int) = (701854633633523087657781085006904198614237271320507422770163994972441205 : Int) * 3952026713160290340164241 * 109329605990727694469488972303227438640435985742567 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH3) = N3.frac (701854633633523087657781085006904198614237271320507422770163994972441205) (432073523414645158586598964812725587885669665158170924844926063637124946647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432073523414645158586598964812725587885669665158170924844926063637124946647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2160367617073225792932994824063627939428348325790854624224630318185624733235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 432073523414645158586598964812725587885669665158170924844926063637124946647 + (701854633633523087657781085006904198614237271320507422770163994972441205 : Int) * 5) * (2160367617073225792932994824063627939428348325790854624224630318185624733235 : Int) = (435582796582812774024887870237760108878740851514773461958776883611987152672 : Int) * 5 * 432073523414645158586598964812725587885669665158170924844926063637124946647 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH3)) = N3.frac (435582796582812774024887870237760108878740851514773461958776883611987152672) (2160367617073225792932994824063627939428348325790854624224630318185624733235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2160367617073225792932994824063627939428348325790854624224630318185624733235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2160367617073225792932994824063627939428348325790854624224630318185624733235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435582796582812774024887870237760108878740851514773461958776883611987152672 : Int) * 2160367617073225792932994824063627939428348325790854624224630318185624733235 = (435582796582812774024887870237760108878740851514773461958776883611987152672 : Int) * 2160367617073225792932994824063627939428348325790854624224630318185624733235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH3)) = q11EdgeS004G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 2 3 q11EdgeS004G031082P06LogH3 q11EdgeS004G031082P06LogH2 q11EdgeS004G031082P06LogH3_exact hBridge32
theorem q11EdgeS004G031082P06LogH1_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 1 5 = q11EdgeS004G031082P06LogH1 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH1 = N3.frac (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433) (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH2 = N3.frac (435582796582812774024887870237760108878740851514773461958776883611987152672) (2160367617073225792932994824063627939428348325790854624224630318185624733235) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2160367617073225792932994824063627939428348325790854624224630318185624733235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (435582796582812774024887870237760108878740851514773461958776883611987152672 : Int) * (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) = (19402280011957355849182247849265839134261655159370084904270862869620488049549670797971979951001888 : Int) * 3952026713160290340164241 * 2160367617073225792932994824063627939428348325790854624224630318185624733235 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH2) = N3.frac (19402280011957355849182247849265839134261655159370084904270862869620488049549670797971979951001888) (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 + (19402280011957355849182247849265839134261655159370084904270862869620488049549670797971979951001888 : Int) * 3) * (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) = (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433 : Int) * 3 * 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH2)) = N3.frac (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433) (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433 : Int) * 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 = (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433 : Int) * 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH2)) = q11EdgeS004G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 1 4 q11EdgeS004G031082P06LogH2 q11EdgeS004G031082P06LogH1 q11EdgeS004G031082P06LogH2_exact hBridge32
theorem q11EdgeS004G031082P06LogH0_exact : hsum (q11EdgeS004G031082P06LogY ^ 2) 0 6 = q11EdgeS004G031082P06LogH0 := by
  have hBridge1 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt2 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge6 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge8 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P06LogH0 = N3.frac (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692) (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P06LogH1 = N3.frac (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433) (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635) := rfl
  have hInt19 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44543265170640421507729 : Int) * (2865345790985233779506609004126571120247090201805299418642408910870631362300142466213562860521418433 : Int) * (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) = (127631857373433692866631904151766645332172920639501854781900874255870687021253901516438906834313256094488923533959552568657 : Int) * 3952026713160290340164241 * 8537830532919829270972280268831915843338485639937788001214414144003032622751778386246772641711249635 := rfl
  have hBridge23 : ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH1) = N3.frac (127631857373433692866631904151766645332172920639501854781900874255870687021253901516438906834313256094488923533959552568657) (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 + (127631857373433692866631904151766645332172920639501854781900874255870687021253901516438906834313256094488923533959552568657 : Int) * 1) * (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) = (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692 : Int) * 1 * 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH1)) = N3.frac (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692) (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692 : Int) * 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 = (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692 : Int) * 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P06LogY ^ 2) * q11EdgeS004G031082P06LogH1)) = q11EdgeS004G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 0 5 q11EdgeS004G031082P06LogH1 q11EdgeS004G031082P06LogH0 q11EdgeS004G031082P06LogH1_exact hBridge32
theorem q11EdgeS004G031082P06LogP0_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P06LogP0 := by
  have hBridge1 : q11EdgeS004G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P06LogP1_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P06LogP1 := by
  have hBridge1 : q11EdgeS004G031082P06LogP1 = N3.frac (44543265170640421507729) (3952026713160290340164241) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (44543265170640421507729 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP0 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44543265170640421507729 : Int) * 3952026713160290340164241 = (44543265170640421507729 : Int) * 3952026713160290340164241 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP0 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 0 q11EdgeS004G031082P06LogP0 q11EdgeS004G031082P06LogP1 q11EdgeS004G031082P06LogP0_exact hBridge19
theorem q11EdgeS004G031082P06LogP2_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P06LogP2 := by
  have hBridge1 : q11EdgeS004G031082P06LogP2 = N3.frac (1984102472061988058979098242705421885606737441) (15618515141532527781355567471889634091490855106081) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP1 = N3.frac (44543265170640421507729) (3952026713160290340164241) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44543265170640421507729 : Int) * (44543265170640421507729 : Int) * (15618515141532527781355567471889634091490855106081 : Int) = (1984102472061988058979098242705421885606737441 : Int) * 3952026713160290340164241 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP1 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (1984102472061988058979098242705421885606737441) (15618515141532527781355567471889634091490855106081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1984102472061988058979098242705421885606737441 : Int) * 15618515141532527781355567471889634091490855106081 = (1984102472061988058979098242705421885606737441 : Int) * 15618515141532527781355567471889634091490855106081 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP1 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 1 q11EdgeS004G031082P06LogP1 q11EdgeS004G031082P06LogP2 q11EdgeS004G031082P06LogP1_exact hBridge19
theorem q11EdgeS004G031082P06LogP3_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P06LogP3 := by
  have hBridge1 : q11EdgeS004G031082P06LogP3 = N3.frac (88378402538780312685126347004589213520392532833013530925925855181489) (61724789059235022655228423544675083983667095022595846406418009091017849521) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP2 = N3.frac (1984102472061988058979098242705421885606737441) (15618515141532527781355567471889634091490855106081) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (15618515141532527781355567471889634091490855106081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61724789059235022655228423544675083983667095022595846406418009091017849521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1984102472061988058979098242705421885606737441 : Int) * (44543265170640421507729 : Int) * (61724789059235022655228423544675083983667095022595846406418009091017849521 : Int) = (88378402538780312685126347004589213520392532833013530925925855181489 : Int) * 15618515141532527781355567471889634091490855106081 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP2 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (88378402538780312685126347004589213520392532833013530925925855181489) (61724789059235022655228423544675083983667095022595846406418009091017849521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61724789059235022655228423544675083983667095022595846406418009091017849521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61724789059235022655228423544675083983667095022595846406418009091017849521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88378402538780312685126347004589213520392532833013530925925855181489 : Int) * 61724789059235022655228423544675083983667095022595846406418009091017849521 = (88378402538780312685126347004589213520392532833013530925925855181489 : Int) * 61724789059235022655228423544675083983667095022595846406418009091017849521 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP2 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 2 q11EdgeS004G031082P06LogP2 q11EdgeS004G031082P06LogP3 q11EdgeS004G031082P06LogP2_exact hBridge19
theorem q11EdgeS004G031082P06LogP4_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P06LogP4 := by
  have hBridge1 : q11EdgeS004G031082P06LogP4 = N3.frac (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481) (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP3 = N3.frac (88378402538780312685126347004589213520392532833013530925925855181489) (61724789059235022655228423544675083983667095022595846406418009091017849521) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (61724789059235022655228423544675083983667095022595846406418009091017849521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88378402538780312685126347004589213520392532833013530925925855181489 : Int) * (44543265170640421507729 : Int) * (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 : Int) = (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481 : Int) * 61724789059235022655228423544675083983667095022595846406418009091017849521 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP3 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481) (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481 : Int) * 243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 = (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481 : Int) * 243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP3 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 3 q11EdgeS004G031082P06LogP3 q11EdgeS004G031082P06LogP4 q11EdgeS004G031082P06LogP3_exact hBridge19
theorem q11EdgeS004G031082P06LogP5_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P06LogP5 := by
  have hBridge1 : q11EdgeS004G031082P06LogP5 = N3.frac (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649) (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP4 = N3.frac (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481) (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3936662619642492106113663758821363224342134859473873135996342656370322408028722892311228481 : Int) * (44543265170640421507729 : Int) * (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 : Int) = (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649 : Int) * 243938015226280836313493721966626166952528161141079657177554689828658074935765096749907789763178561 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP4 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649) (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649 : Int) * 964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 = (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649 : Int) * 964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP4 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 4 q11EdgeS004G031082P06LogP4 q11EdgeS004G031082P06LogP5 q11EdgeS004G031082P06LogP4_exact hBridge19
theorem q11EdgeS004G031082P06LogP6_exact : (q11EdgeS004G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P06LogP6 := by
  have hBridge1 : q11EdgeS004G031082P06LogP6 = N3.frac (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121) (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441) := rfl
  have hBridge2 : q11EdgeS004G031082P06LogP5 = N3.frac (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649) (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201) := rfl
  have hBridge3 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hInt4 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge8 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge10 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge9.trans hBridge8
  have hInt11 : (964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175351806954083499892544542614951201965830434709553760664471470466323507965838739591787993047071601415318226429649 : Int) * (44543265170640421507729 : Int) * (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 : Int) = (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121 : Int) * 964049552529563512190517987316855352400049595057553517921906942151331850665028325836012961834570226705990009321894950037201 * 3952026713160290340164241 := rfl
  have hBridge15 : (q11EdgeS004G031082P06LogP5 * (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121) (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121 : Int) * 3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 = (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121 : Int) * 3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 := rfl
  have hBridge19 : (q11EdgeS004G031082P06LogP5 * (q11EdgeS004G031082P06LogY ^ 2)) = q11EdgeS004G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06LogY ^ 2) 5 q11EdgeS004G031082P06LogP5 q11EdgeS004G031082P06LogP6 q11EdgeS004G031082P06LogP5_exact hBridge19
def q11EdgeS004G031082P06LogPositive : QI := ⟨((527781143651 : Rat) / 1099511627776), ((263890571827 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P06LogPositive_exact : logPos q11EdgeS004G031082P06LogArgument q11EdgeS004G031082P06LogK = q11EdgeS004G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P06LogArgument q11EdgeS004G031082P06LogK q11EdgeS004G031082P06LogDown q11EdgeS004G031082P06LogUp q11EdgeS004G031082P06LogY q11EdgeS004G031082P06LogH0 q11EdgeS004G031082P06LogP6 q11EdgeS004G031082P06LogPositive
    q11EdgeS004G031082P06LogDown_exact q11EdgeS004G031082P06LogUp_exact q11EdgeS004G031082P06LogY_exact q11EdgeS004G031082P06LogH0_exact q11EdgeS004G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06LogDown = N3.frac (888458873303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P06LogUp = N3.frac (111057359163) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G031082P06LogY = N3.frac (-211052754473) (1987970501079) := rfl
  have hBridge7 : q11EdgeS004G031082P06LogH0 = N3.frac (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692) (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035) := rfl
  have hBridge8 : q11EdgeS004G031082P06LogP6 = N3.frac (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121) (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (888458873303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888458873302 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1987970501079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1987970501078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-211052754473 : Int) * 1 < (0 : Int) * 1987970501079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211052754472 rfl
  have hBridge16 : q11EdgeS004G031082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P06LogY) = N3.frac (211052754473) (1987970501079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-211052754473) (1987970501079))
  have hInt18 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-211052754473 : Int) * (33869366195908156619534761460241703979333908747653874982048643849552485460297245305776892571044271190804139249800282803870692 : Int) * (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) = (-7148223027901130196280699685957015301185506509001980191373349712922222264779016903118382316313504276846013336520201500891285172716605316 : Int) * 1987970501079 * 33741734338534722926668129556089937334001735827014373127266742975296614773275991404260453664209957934709650326266323251302035 := rfl
  have hBridge22 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0) = N3.frac (-7148223027901130196280699685957015301185506509001980191373349712922222264779016903118382316313504276846013336520201500891285172716605316) (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7148223027901130196280699685957015301185506509001980191373349712922222264779016903118382316313504276846013336520201500891285172716605316 : Int) * (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) = (-14296446055802260392561399371914030602371013018003960382746699425844444529558033806236764632627008553692026673040403001782570345433210632 : Int) * 1 * 67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) = N3.frac (-14296446055802260392561399371914030602371013018003960382746699425844444529558033806236764632627008553692026673040403001782570345433210632) (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7574067384399429984915346763964628760464969557559365377945444326017410656031919573496948973122023232044818298938300978816416384269456296694349869302954014366839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211052754473 : Int) * (7810742035306690418627816769808681181241968073584743009384516020486794402325910874786548916153276506313191623636574385911740029128257121 : Int) * (7574067384399429984915346763964628760464969557559365377945444326017410656031919573496948973122023232044818298938300978816416384269456296694349869302954014366839 : Int) = (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 1987970501079 * 3809949584407059553117176289160827861610841959114215680796674601779955366898727990487394793527431241977041404208499725562046911857096309427399929441 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) = N3.frac (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233) (7574067384399429984915346763964628760464969557559365377945444326017410656031919573496948973122023232044818298938300978816416384269456296694349869302954014366839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1987970501079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-211052754473 : Int) * (-211052754473 : Int) * (3952026713160290340164241 : Int) = (44543265170640421507729 : Int) * 1987970501079 * 1987970501079 := rfl
  have hBridge37 : (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) = N3.frac (44543265170640421507729) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P06LogY ^ 2) = (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogY) := pow_two q11EdgeS004G031082P06LogY
  have hBridge39 : (q11EdgeS004G031082P06LogY ^ 2) = N3.frac (44543265170640421507729) (3952026713160290340164241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3952026713160290340164241 - (44543265170640421507729 : Int) * 1) * (3952026713160290340164241 : Int) = (3907483447989649918656512 : Int) * 1 * 3952026713160290340164241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2)) = N3.frac (3907483447989649918656512) (3952026713160290340164241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7574067384399429984915346763964628760464969557559365377945444326017410656031919573496948973122023232044818298938300978816416384269456296694349869302954014366839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3952026713160290340164241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7488700124405932269019304295474590138807044759066538348480647413272283936300965683331354652129627374625017168926527537584886637467815532878531872129789930242048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3907483447989649918656512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 3952026713160290340164241 * (7488700124405932269019304295474590138807044759066538348480647413272283936300965683331354652129627374625017168926527537584886637467815532878531872129789930242048 : Int) = (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 7574067384399429984915346763964628760464969557559365377945444326017410656031919573496948973122023232044818298938300978816416384269456296694349869302954014366839 * (3907483447989649918656512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))) = N3.frac (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233) (7488700124405932269019304295474590138807044759066538348480647413272283936300965683331354652129627374625017168926527537584886637467815532878531872129789930242048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7488700124405932269019304295474590138807044759066538348480647413272283936300965683331354652129627374625017168926527537584886637467815532878531872129789930242048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * (3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 : Int) = (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 1 * 7488700124405932269019304295474590138807044759066538348480647413272283936300965683331354652129627374625017168926527537584886637467815532878531872129789930242048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2)))) = N3.frac (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233) (3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G031082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G031082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((111057359163 : Int) * 1099511627776 - (888458873303 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (888458873303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (888458873303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (888458873303 : Int) = (1 : Int) * 1099511627776 * (888458873303 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) / q11EdgeS004G031082P06LogDown) = N3.frac (1) (888458873303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14296446055802260392561399371914030602371013018003960382746699425844444529558033806236764632627008553692026673040403001782570345433210632 : Int) * 3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 - (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765) * (131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840 : Int) = (-27931563164119820484395687708861271516458733041004488821383746902370098537064751739307256175878243188485804022069094567068559242736601212800501368671757017045947 : Int) * 67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 * 3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) = N3.frac (-27931563164119820484395687708861271516458733041004488821383746902370098537064751739307256175878243188485804022069094567068559242736601212800501368671757017045947) (131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27931563164119820484395687708861271516458733041004488821383746902370098537064751739307256175878243188485804022069094567068559242736601212800501368671757017045947 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840) * (12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000 : Int) = (5999272912833275141018651210320162390741125162294490692579554255976069897901274007630030761836897785420900353375586460419236737483795493207682065495664225309898311920318816053 : Int) * 131052252177103814707837825170805327429123283283664421098411329732264968885266899458298706412268479055937800456214231907735516155686771825374307762271323779235840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogK : Rat) * L2.lo)) = N3.frac (5999272912833275141018651210320162390741125162294490692579554255976069897901274007630030761836897785420900353375586460419236737483795493207682065495664225309898311920318816053) (12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14296446055802260392561399371914030602371013018003960382746699425844444529558033806236764632627008553692026673040403001782570345433210632 : Int) * 3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 + (1648478621029523230176878198286463548528596701037585563318433394519734456932921247982406154683901730121397266184370157252631218615811918384826852233 : Int) * 67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765) * (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) = (-9310521054668142326974540360916296680859560197535829017437038637645936066482790109107317229506491585885976966986865586145217777242972342499131511461606379129879 : Int) * 67077572520251373755168870885559802557865140156285549810347539270292714589481906610288150926263331684126255525484538469093894958122395765 * 3744350062202966134509652147737295069403522379533269174240323706636141968150482841665677326064813687312508584463263768792443318733907766439265936064894965121024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) = N3.frac (-9310521054668142326974540360916296680859560197535829017437038637645936066482790109107317229506491585885976966986865586145217777242972342499131511461606379129879) (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (888458873303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9310521054668142326974540360916296680859560197535829017437038637645936066482790109107317229506491585885976966986865586145217777242972342499131511461606379129879 : Int) * 888458873303 + (1 : Int) * 43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280) * (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) = (-9310521054618973946341870844461466086912129642120234704980556032372707832488553025201800539676106293023749661674042483029800964480789996157005434981462353284119 : Int) * 43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 * 888458873303 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) / q11EdgeS004G031082P06LogDown)) = N3.frac (-9310521054618973946341870844461466086912129642120234704980556032372707832488553025201800539676106293023749661674042483029800964480789996157005434981462353284119) (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9310521054618973946341870844461466086912129642120234704980556032372707832488553025201800539676106293023749661674042483029800964480789996157005434981462353284119 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280) * (4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000 : Int) = (1999757637619449036540630961824440099740595579833846688540591841496762407726121487035140701515644726159665229570732913978599229246410652386175946393803686657094435086691333529 : Int) * 43684084059034604902612608390268442476374427761221473699470443244088322961755633152766235470756159685312600152071410635911838718562257275124769254090441259745280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) / q11EdgeS004G031082P06LogDown)) + ((q11EdgeS004G031082P06LogK : Rat) * L2.hi)) = N3.frac (1999757637619449036540630961824440099740595579833846688540591841496762407726121487035140701515644726159665229570732913978599229246410652386175946393803686657094435086691333529) (4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (527781143651 : Int) * 12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000 ≤ (5999272912833275141018651210320162390741125162294490692579554255976069897901274007630030761836897785420900353375586460419236737483795493207682065495664225309898311920318816053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3557691416622044323407153049853921740097639500526149912388938027822244883887342717030138711273214379754256114168455711281816382156404655644909078674598600544325847315149488128 rfl
  have hInt115 : (5999272912833275141018651210320162390741125162294490692579554255976069897901274007630030761836897785420900353375586460419236737483795493207682065495664225309898311920318816053 : Int) * 1099511627776 < ((527781143651 : Int)+1) * 12498116700849896879943640248375447028076484993330423459855206464029786003615083642797346726633880525201587720509932699941207519119908506905966545321590784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8940425284227852556536487198521525287978845492804273547466268436207541119727740925767208015360666145447331606341476988659391136963503851261057466646992183455674152684850511871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogK : Rat) * L2.lo))) = N3.frac (527781143651) 1099511627776 := root129_rdn_cert (527781143651 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((527781143654 : Int)-1) * 4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000 < (1999757637619449036540630961824440099740595579833846688540591841496762407726121487035140701515644726159665229570732913978599229246410652386175946393803686657094435086691333529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042793008473756640496512871147624485415675149839421037171064471265755872858235671055276987170534006500741070938559542757236938618856106326195085603456276719155802542916501503 rfl
  have hInt119 : (1999757637619449036540630961824440099740595579833846688540591841496762407726121487035140701515644726159665229570732913978599229246410652386175946393803686657094435086691333529 : Int) * 1099511627776 ≤ (527781143654 : Int) * 4166038900283298959981213416125149009358828331110141153285068821343262001205027880932448908877960175067195906836644233313735839706636168968655515107196928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2123245891809542319484700544977524523943153181270720116114004350077506128346792209877171921707426168566454835898084690556498901087780062642460429503740651280844197457083498496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) / q11EdgeS004G031082P06LogDown)) + ((q11EdgeS004G031082P06LogK : Rat) * L2.hi))) = N3.frac (527781143654) 1099511627776 := root129_rup_cert (527781143654 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P06LogPositive.lo = N3.frac (527781143651) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G031082P06LogPositive.hi = N3.frac (263890571827) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (527781143651 : Int) * 1099511627776 = (527781143651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogK : Rat) * L2.lo))) = q11EdgeS004G031082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (527781143654 : Int) * 549755813888 = (263890571827 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P06LogY * q11EdgeS004G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P06LogY) * q11EdgeS004G031082P06LogP6) / ((1 : Rat) - (q11EdgeS004G031082P06LogY ^ 2))))) + ((q11EdgeS004G031082P06LogUp - q11EdgeS004G031082P06LogDown) / q11EdgeS004G031082P06LogDown)) + ((q11EdgeS004G031082P06LogK : Rat) * L2.hi))) = q11EdgeS004G031082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P06LogValue : QI := ⟨((527781143651 : Rat) / 1099511627776), ((263890571827 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P06LogValue_exact : logI q11EdgeS004G031082P06LogArgument = q11EdgeS004G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P06LogArgument q11EdgeS004G031082P06LogK q11EdgeS004G031082P06LogPositive q11EdgeS004G031082P06LogValue q11EdgeS004G031082P06LogK_exact q11EdgeS004G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06LogArgument = N3.frac (65922360202014067419871092966454371257091601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (65922360202014067419871092966454371257091601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65922360202014067419871092966454371257091600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P06LogPositive.lo = N3.frac (527781143651) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P06LogPositive.hi = N3.frac (263890571827) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G031082P06LogValue.lo = N3.frac (527781143651) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P06LogValue.hi = N3.frac (263890571827) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (527781143651 : Int) * 1099511627776 = (527781143651 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P06LogPositive.lo = q11EdgeS004G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (263890571827 : Int) * 549755813888 = (263890571827 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G031082P06LogPositive.hi = q11EdgeS004G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P06AtanMagnitude : Rat := ((5436914341659235725801 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P06AtanReduced : Rat := ((5436914341659235725801 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P06AtanRatio : Rat := ((3657303478686942903204 : Rat) / 40431214875577707177403)
def q11EdgeS004G031082P06AtanDown : Rat := ((99458987653 : Rat) / 1099511627776)
def q11EdgeS004G031082P06AtanUp : Rat := ((49729493827 : Rat) / 549755813888)
def q11EdgeS004G031082P06AtanIndex : Nat := 3
theorem q11EdgeS004G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P06AtanArgument = q11EdgeS004G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P06AtanArgument = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (5436914341659235725801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5436914341659235725801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P06AtanMagnitude = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5436914341659235725801 : Int) * 6030117962650000000000 = (5436914341659235725801 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P06AtanArgument = q11EdgeS004G031082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P06AtanMagnitude = q11EdgeS004G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P06AtanMagnitude = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (5436914341659235725801 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593203620990764274199 rfl
  have hBridge6 : q11EdgeS004G031082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P06AtanReduced = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5436914341659235725801 : Int) * 6030117962650000000000 = (5436914341659235725801 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P06AtanMagnitude = q11EdgeS004G031082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P06AtanIndex_exact : atIdx q11EdgeS004G031082P06AtanReduced = q11EdgeS004G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P06AtanReduced = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt12 : (1 : Int) * 6030117962650000000000 ≤ (5436914341659235725801 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37465196770623885806408 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt24 : (3 : Int) * 6030117962650000000000 ≤ (5436914341659235725801 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25404960845323885806408 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt36 : (5 : Int) * 6030117962650000000000 ≤ (5436914341659235725801 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13344724920023885806408 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P06AtanIndex]
theorem q11EdgeS004G031082P06AtanRatio_exact : (q11EdgeS004G031082P06AtanReduced - (q11EdgeS004G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P06AtanReduced * ((q11EdgeS004G031082P06AtanIndex : Rat) / 4)) = q11EdgeS004G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P06AtanReduced = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5436914341659235725801 : Int) * 4 - (3 : Int) * 6030117962650000000000) * (6030117962650000000000 : Int) = (914325869671735725801 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P06AtanReduced - ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (914325869671735725801) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5436914341659235725801 : Int) * (3 : Int) * (24120471850600000000000 : Int) = (16310743024977707177403 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P06AtanReduced * ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (16310743024977707177403) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 24120471850600000000000 + (16310743024977707177403 : Int) * 1) * (24120471850600000000000 : Int) = (40431214875577707177403 : Int) * 1 * 24120471850600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P06AtanReduced * ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40431214875577707177403) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40431214875577707177403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40431214875577707177403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (914325869671735725801 : Int) * 24120471850600000000000 * (40431214875577707177403 : Int) = (3657303478686942903204 : Int) * 6030117962650000000000 * (40431214875577707177403 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P06AtanReduced - ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P06AtanReduced * ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3657303478686942903204) (40431214875577707177403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P06AtanRatio = N3.frac (3657303478686942903204) (40431214875577707177403) := rfl
  have hInt35 : (40431214875577707177403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (40431214875577707177403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3657303478686942903204 : Int) * 40431214875577707177403 = (3657303478686942903204 : Int) * 40431214875577707177403 := rfl
  have hBridge38 : ((q11EdgeS004G031082P06AtanReduced - ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P06AtanReduced * ((q11EdgeS004G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P06AtanDown_exact : rdn q11EdgeS004G031082P06AtanRatio = q11EdgeS004G031082P06AtanDown := by
  have hBridge1 : q11EdgeS004G031082P06AtanRatio = N3.frac (3657303478686942903204) (40431214875577707177403) := rfl
  have hInt2 : 0 < (40431214875577707177403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99458987653 : Int) * 40431214875577707177403 ≤ (3657303478686942903204 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16034805219626788189145 rfl
  have hInt4 : (3657303478686942903204 : Int) * 1099511627776 < ((99458987653 : Int)+1) * 40431214875577707177403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24396409655950918988257 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P06AtanRatio) = N3.frac (99458987653) 1099511627776 := root129_rdn_cert (99458987653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99458987653 : Int) * 1099511627776 = (99458987653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P06AtanRatio) = q11EdgeS004G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P06AtanUp_exact : rup q11EdgeS004G031082P06AtanRatio = q11EdgeS004G031082P06AtanUp := by
  have hBridge1 : q11EdgeS004G031082P06AtanRatio = N3.frac (3657303478686942903204) (40431214875577707177403) := rfl
  have hInt2 : 0 < (40431214875577707177403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99458987654 : Int)-1) * 40431214875577707177403 < (3657303478686942903204 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16034805219626788189144 rfl
  have hInt4 : (3657303478686942903204 : Int) * 1099511627776 ≤ (99458987654 : Int) * 40431214875577707177403 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24396409655950918988258 rfl
  have hBridge5 : (rup q11EdgeS004G031082P06AtanRatio) = N3.frac (99458987654) 1099511627776 := root129_rup_cert (99458987654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P06AtanUp = N3.frac (49729493827) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99458987654 : Int) * 549755813888 = (49729493827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P06AtanRatio) = q11EdgeS004G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P06AtanH0 : Rat := ((8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G031082P06AtanH1 : Rat := ((2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G031082P06AtanH2 : Rat := ((1217313889040356446311501212572245785083363454500124711088702780833027941613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082P06AtanH3 : Rat := ((143773999010263410773859631526050178265212594628559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082P06AtanH4 : Rat := ((13209155203736284463732255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P06AtanP1 : Rat := ((9892090224959606448409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082P06AtanP2 : Rat := ((97853449018741397311308903043060134778631281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082P06AtanP3 : Rat := ((967975146516874969804744262789546128468073567210632168986560081929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082P06AtanP4 : Rat := ((9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P06AtanP5 : Rat := ((94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082P06AtanP6 : Rat := ((936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082P06AtanH6_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 6 0 = q11EdgeS004G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P06AtanH5_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 5 1 = q11EdgeS004G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9892090224959606448409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH6)) = q11EdgeS004G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 5 0 q11EdgeS004G031082P06AtanH6 q11EdgeS004G031082P06AtanH5 q11EdgeS004G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee974711197bf73f : q11EdgeS004G031082P06AtanH4 = N3.frac (13209155203736284463732255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanH4_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 4 2 = q11EdgeS004G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH4 = N3.frac (13209155203736284463732255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee974711197bf73f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9892090224959606448409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9892090224959606448409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH5) = N3.frac (-9892090224959606448409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9892090224959606448409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209155203736284463732255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH5)) = N3.frac (13209155203736284463732255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209155203736284463732255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209155203736284463732255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH5)) = q11EdgeS004G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 4 1 q11EdgeS004G031082P06AtanH5 q11EdgeS004G031082P06AtanH4 q11EdgeS004G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9aa53c9a921030ee : q11EdgeS004G031082P06AtanH3 = N3.frac (143773999010263410773859631526050178265212594628559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanH3_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 3 3 = q11EdgeS004G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH3 = N3.frac (143773999010263410773859631526050178265212594628559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9aa53c9a921030ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH4 = N3.frac (13209155203736284463732255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee974711197bf73f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9892090224959606448409 : Int) * (13209155203736284463732255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130666155070854018329309558980262954389246732295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH4) = N3.frac (-130666155070854018329309558980262954389246732295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130666155070854018329309558980262954389246732295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143773999010263410773859631526050178265212594628559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH4)) = N3.frac (143773999010263410773859631526050178265212594628559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143773999010263410773859631526050178265212594628559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143773999010263410773859631526050178265212594628559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH4)) = q11EdgeS004G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 3 2 q11EdgeS004G031082P06AtanH4 q11EdgeS004G031082P06AtanH3 q11EdgeS004G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4448facdb95ccea5 : q11EdgeS004G031082P06AtanH2 = N3.frac (1217313889040356446311501212572245785083363454500124711088702780833027941613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanH2_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 2 4 = q11EdgeS004G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH2 = N3.frac (1217313889040356446311501212572245785083363454500124711088702780833027941613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4448facdb95ccea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH3 = N3.frac (143773999010263410773859631526050178265212594628559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9aa53c9a921030ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9892090224959606448409 : Int) * (143773999010263410773859631526050178265212594628559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1422225370212778817944791088519349277016577206935845377914063332551512631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH3) = N3.frac (-1422225370212778817944791088519349277016577206935845377914063332551512631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1422225370212778817944791088519349277016577206935845377914063332551512631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217313889040356446311501212572245785083363454500124711088702780833027941613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH3)) = N3.frac (1217313889040356446311501212572245785083363454500124711088702780833027941613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217313889040356446311501212572245785083363454500124711088702780833027941613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217313889040356446311501212572245785083363454500124711088702780833027941613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH3)) = q11EdgeS004G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 2 3 q11EdgeS004G031082P06AtanH3 q11EdgeS004G031082P06AtanH2 q11EdgeS004G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f219e1ac3957884b : q11EdgeS004G031082P06AtanH1 = N3.frac (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanH1_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 1 5 = q11EdgeS004G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH1 = N3.frac (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f219e1ac3957884b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH2 = N3.frac (1217313889040356446311501212572245785083363454500124711088702780833027941613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4448facdb95ccea5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9892090224959606448409 : Int) * (1217313889040356446311501212572245785083363454500124711088702780833027941613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12041778822483673001694345962366446591033894370448418775906351117575417572826983952808710748743717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH2) = N3.frac (-12041778822483673001694345962366446591033894370448418775906351117575417572826983952808710748743717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12041778822483673001694345962366446591033894370448418775906351117575417572826983952808710748743717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH2)) = N3.frac (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH2)) = q11EdgeS004G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 1 4 q11EdgeS004G031082P06AtanH2 q11EdgeS004G031082P06AtanH1 q11EdgeS004G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9f904e1fd94ed68 : q11EdgeS004G031082P06AtanH0 = N3.frac (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanH0_exact : hsum (-q11EdgeS004G031082P06AtanDown ^ 2) 0 6 = q11EdgeS004G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge8 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (-9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P06AtanH0 = N3.frac (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f904e1fd94ed68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P06AtanH1 = N3.frac (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f219e1ac3957884b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9892090224959606448409 : Int) * (2455023247666167472164555724663466245775089828951485530512926705917088365703812851323712499663001563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24285311470287082206400253569279140826343425530556308838827450307531015573252048757940111889191340362015232651251045863267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH1) = N3.frac (-24285311470287082206400253569279140826343425530556308838827450307531015573252048757940111889191340362015232651251045863267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24285311470287082206400253569279140826343425530556308838827450307531015573252048757940111889191340362015232651251045863267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH1)) = N3.frac (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P06AtanDown ^ 2)) * q11EdgeS004G031082P06AtanH1)) = q11EdgeS004G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P06AtanDown ^ 2) 0 5 q11EdgeS004G031082P06AtanH1 q11EdgeS004G031082P06AtanH0 q11EdgeS004G031082P06AtanH1_exact hBridge33
theorem q11EdgeS004G031082P06AtanP0_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7391f49d6f972b3 : q11EdgeS004G031082P06AtanP1 = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP1_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP1 = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7391f49d6f972b3
  have hBridge2 : q11EdgeS004G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP0 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9892090224959606448409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9892090224959606448409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP0 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 0 q11EdgeS004G031082P06AtanP0 q11EdgeS004G031082P06AtanP1 q11EdgeS004G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e33af4248879bb8 : q11EdgeS004G031082P06AtanP2 = N3.frac (97853449018741397311308903043060134778631281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP2_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP2 = N3.frac (97853449018741397311308903043060134778631281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e33af4248879bb8
  have hBridge2 : q11EdgeS004G031082P06AtanP1 = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b7391f49d6f972b3
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9892090224959606448409 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97853449018741397311308903043060134778631281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP1 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (97853449018741397311308903043060134778631281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97853449018741397311308903043060134778631281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97853449018741397311308903043060134778631281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP1 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 1 q11EdgeS004G031082P06AtanP1 q11EdgeS004G031082P06AtanP2 q11EdgeS004G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6622b681e047ed4 : q11EdgeS004G031082P06AtanP3 = N3.frac (967975146516874969804744262789546128468073567210632168986560081929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP3_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP3 = N3.frac (967975146516874969804744262789546128468073567210632168986560081929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6622b681e047ed4
  have hBridge2 : q11EdgeS004G031082P06AtanP2 = N3.frac (97853449018741397311308903043060134778631281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1e33af4248879bb8
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97853449018741397311308903043060134778631281 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (967975146516874969804744262789546128468073567210632168986560081929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP2 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (967975146516874969804744262789546128468073567210632168986560081929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (967975146516874969804744262789546128468073567210632168986560081929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (967975146516874969804744262789546128468073567210632168986560081929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP2 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 2 q11EdgeS004G031082P06AtanP2 q11EdgeS004G031082P06AtanP3 q11EdgeS004G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77926e99891d5862 : q11EdgeS004G031082P06AtanP4 = N3.frac (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP4_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP4 = N3.frac (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77926e99891d5862
  have hBridge2 : q11EdgeS004G031082P06AtanP3 = N3.frac (967975146516874969804744262789546128468073567210632168986560081929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6622b681e047ed4
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (967975146516874969804744262789546128468073567210632168986560081929 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP3 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP3 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 3 q11EdgeS004G031082P06AtanP3 q11EdgeS004G031082P06AtanP4 q11EdgeS004G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aeb2b4d11450d8a0 : q11EdgeS004G031082P06AtanP5 = N3.frac (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP5_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP5 = N3.frac (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeb2b4d11450d8a0
  have hBridge2 : q11EdgeS004G031082P06AtanP4 = N3.frac (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77926e99891d5862
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9575297484863421732333045707520395985030073965669425551468993066343377199169979751700961 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP4 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP4 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 4 q11EdgeS004G031082P06AtanP4 q11EdgeS004G031082P06AtanP5 q11EdgeS004G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0652e421f01d458 : q11EdgeS004G031082P06AtanP6 = N3.frac (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanP6_exact : (q11EdgeS004G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P06AtanP6 = N3.frac (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0652e421f01d458
  have hBridge2 : q11EdgeS004G031082P06AtanP5 = N3.frac (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeb2b4d11450d8a0
  have hBridge3 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99458987653 : Int) * (99458987653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9892090224959606448409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P06AtanDown ^ 2) = (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanDown) := pow_two q11EdgeS004G031082P06AtanDown
  have hBridge10 : (q11EdgeS004G031082P06AtanDown ^ 2) = N3.frac (9892090224959606448409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94719706651097759305510284720506932637064354794919448522632846798303501688135072322633157771727466861842221049 : Int) * (9892090224959606448409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P06AtanP5 * (q11EdgeS004G031082P06AtanDown ^ 2)) = N3.frac (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P06AtanP5 * (q11EdgeS004G031082P06AtanDown ^ 2)) = q11EdgeS004G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P06AtanDown ^ 2) 5 q11EdgeS004G031082P06AtanP5 q11EdgeS004G031082P06AtanP6 q11EdgeS004G031082P06AtanP5_exact hBridge19
def q11EdgeS004G031082P06AtanSeries : QI := ⟨((13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227 : Rat) / (45045 * 2 ^ 520)), ((13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G031082P06AtanShifted : QI := ⟨((10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P06AtanPositive : QI := ⟨((10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P06AtanValue : QI := ⟨((403362993735 : Rat) / 549755813888), ((50420374217 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_03b823c93b41238a : q11EdgeS004G031082P06AtanSeries.lo = N3.frac (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91e45f8fd2457228 : q11EdgeS004G031082P06AtanSeries.hi = N3.frac (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanSeries_exact : atser q11EdgeS004G031082P06AtanRatio = q11EdgeS004G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P06AtanRatio q11EdgeS004G031082P06AtanDown q11EdgeS004G031082P06AtanUp q11EdgeS004G031082P06AtanH0 q11EdgeS004G031082P06AtanP6 q11EdgeS004G031082P06AtanSeries
    q11EdgeS004G031082P06AtanDown_exact q11EdgeS004G031082P06AtanUp_exact q11EdgeS004G031082P06AtanH0_exact q11EdgeS004G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06AtanDown = N3.frac (99458987653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P06AtanUp = N3.frac (49729493827) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082P06AtanH0 = N3.frac (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9f904e1fd94ed68
  have hBridge7 : q11EdgeS004G031082P06AtanP6 = N3.frac (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0652e421f01d458
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99458987653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99458987653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (99458987653 : Int) * (8923210516100851180951359677421157003726087146622703163119407220105812994715102690633781037226486245563389258234319018684573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (887493484545994315309031750950192917314567376509949434550177167669183107994896352760372306926214628862063458263559963860212022308577169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) = N3.frac (887493484545994315309031750950192917314567376509949434550177167669183107994896352760372306926214628862063458263559963860212022308577169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99458987653 : Int) * (936975884274365564988145572943401855367398880963606135698931368108832377004173475735671866618147257652621344297226579399755192361041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) = N3.frac (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat)) = N3.frac (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((887493484545994315309031750950192917314567376509949434550177167669183107994896352760372306926214628862063458263559963860212022308577169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) - ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat))) = N3.frac (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((887493484545994315309031750950192917314567376509949434550177167669183107994896352760372306926214628862063458263559963860212022308577169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (93190672905202881592564339630744416000803417080485319392835057466030757344704730852664283273633770964607876045542120322663675828259416737226773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13947879246696645219664684396580667924120985648708260166197720679263296380236142166835414322330032898401359353564328624951975845691271992570501028204627050413117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) + ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat))) = N3.frac (13947879246696645219664684396580667924120985648708260166197720679263296380236142166835414322330032898401359353564328624951975845691271992570501028204627050413117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49729493827 : Int) * 1099511627776 - (99458987653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G031082P06AtanUp - q11EdgeS004G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13947879246696645219664684396580667924120985648708260166197720679263296380236142166835414322330032898401359353564328624951975845691271992570501028204627050413117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) + ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P06AtanUp - q11EdgeS004G031082P06AtanDown)) = N3.frac (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P06AtanSeries.lo = N3.frac (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b823c93b41238a
  have hBridge52 : q11EdgeS004G031082P06AtanSeries.hi = N3.frac (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e45f8fd2457228
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) - ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat))) = q11EdgeS004G031082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanH0) + ((q11EdgeS004G031082P06AtanDown * q11EdgeS004G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P06AtanUp - q11EdgeS004G031082P06AtanDown)) = q11EdgeS004G031082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6ddd1a055e4d450 : q11EdgeS004G031082P06AtanShifted.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d30f752f7ee366dc : q11EdgeS004G031082P06AtanShifted.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanShifted_exact : atanS q11EdgeS004G031082P06AtanReduced = q11EdgeS004G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P06AtanReduced q11EdgeS004G031082P06AtanRatio q11EdgeS004G031082P06AtanIndex q11EdgeS004G031082P06AtanSeries q11EdgeS004G031082P06AtanShifted
    q11EdgeS004G031082P06AtanIndex_exact q11EdgeS004G031082P06AtanRatio_exact q11EdgeS004G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P06AtanSeries.lo = N3.frac (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03b823c93b41238a
  have hBridge9 : q11EdgeS004G031082P06AtanSeries.hi = N3.frac (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e45f8fd2457228
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13947879246695999408301451340611231453247344589905374598517352915999904033287902573687015518545223934918273071531543892370980238797435933297011190446638068876227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P06AtanSeries.lo) = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13947879246837264383113668266643251971337018824950705769534064304753747105482467036810550664688352086813854349405223029064339607019597446634974569016248891391037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P06AtanSeries.hi) = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P06AtanShifted.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ddd1a055e4d450
  have hBridge21 : q11EdgeS004G031082P06AtanShifted.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d30f752f7ee366dc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P06AtanSeries.lo) = q11EdgeS004G031082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P06AtanSeries.hi) = q11EdgeS004G031082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_09f7f3adf0ce81d3 : q11EdgeS004G031082P06AtanPositive.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee8a5bb3c904058b : q11EdgeS004G031082P06AtanPositive.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P06AtanPositive_exact : atanP q11EdgeS004G031082P06AtanMagnitude = q11EdgeS004G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P06AtanMagnitude q11EdgeS004G031082P06AtanReduced q11EdgeS004G031082P06AtanShifted q11EdgeS004G031082P06AtanPositive
    q11EdgeS004G031082P06AtanReduced_exact q11EdgeS004G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06AtanMagnitude = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hInt5 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (5436914341659235725801 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593203620990764274199 rfl
  have hBridge8 : q11EdgeS004G031082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P06AtanShifted.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ddd1a055e4d450
  have hBridge10 : q11EdgeS004G031082P06AtanShifted.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d30f752f7ee366dc
  have hBridge11 : q11EdgeS004G031082P06AtanPositive.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f7f3adf0ce81d3
  have hBridge12 : q11EdgeS004G031082P06AtanPositive.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8a5bb3c904058b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G031082P06AtanShifted.lo = q11EdgeS004G031082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G031082P06AtanShifted.hi = q11EdgeS004G031082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G031082P06AtanValue_exact : atanI q11EdgeS004G031082P06AtanArgument = q11EdgeS004G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P06AtanArgument q11EdgeS004G031082P06AtanMagnitude q11EdgeS004G031082P06AtanPositive q11EdgeS004G031082P06AtanValue
    q11EdgeS004G031082P06AtanMagnitude_exact q11EdgeS004G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06AtanArgument = N3.frac (5436914341659235725801) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (5436914341659235725801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5436914341659235725801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P06AtanPositive.lo = N3.frac (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09f7f3adf0ce81d3
  have hBridge10 : q11EdgeS004G031082P06AtanPositive.hi = N3.frac (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8a5bb3c904058b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (806725987470 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4563108515976290978807364897722910283631970621469816526549146854250405834997453646599864743016675966335515300232351824180944103745993928473584998434493970551779390051355459584 rfl
  have hInt13 : (10818589543402706216648759695270913414451109072055002021010647056796534860936778461529594819059878604790046935877826314483123309161730511428113168576055770680553694738184075859 : Int) * 1099511627776 < ((806725987470 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10181879477291880074667048091637010097527893474931168817678339113338628850907402885871825387865359309550653768420242515680075028364946824535133354091850221448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P06AtanPositive.lo) = N3.frac (806725987470) 1099511627776 := root129_rdn_cert (806725987470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((806725987472 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4630826761789923218444009071098871537458628549693587835229422992652016578979013960053622801822439109660424768142811767171003970287875247723269687196401919857545094519718936575 rfl
  have hInt17 : (10818589543416178294492123393403648874293347888868722900541807625539412884873779810633812495460177854470519465039325027681578692881697031829410209376563739642753735417370576301 : Int) * 1099511627776 ≤ (806725987472 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10114161231478247835030403918261048843701235546707397508998062974937018106925842572418067329059596166225744300509782572690015161823065505285448665329942272142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G031082P06AtanPositive.hi) = N3.frac (806725987472) 1099511627776 := root129_rup_cert (806725987472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P06AtanValue.lo = N3.frac (403362993735) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P06AtanValue.hi = N3.frac (50420374217) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (806725987470 : Int) * 549755813888 = (403362993735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P06AtanPositive.lo) = q11EdgeS004G031082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (806725987472 : Int) * 68719476736 = (50420374217 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P06AtanPositive.hi) = q11EdgeS004G031082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P06 : EV := ⟨⟨((50330881933 : Rat) / 1099511627776), ((25165440969 : Rat) / 549755813888)⟩, ⟨((527781143651 : Rat) / 2199023255552), ((263890571827 : Rat) / 1099511627776)⟩, ⟨((403362993735 : Rat) / 549755813888), ((50420374217 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G031082P06AtU_exact : edge q11EdgeS004G031082P06U q11EdgeS004G031082Y = q11EdgeS004G031082P06 := by
  refine q11Edge082_exact q11EdgeS004G031082P06U q11EdgeS004G031082Y q11EdgeS004G031082P06LogArgument q11EdgeS004G031082P06AtanArgument q11EdgeS004G031082P06LogValue q11EdgeS004G031082P06AtanValue q11EdgeS004G031082P06
    q11EdgeS004G031082P06LogArgument_exact q11EdgeS004G031082P06AtanArgument_exact q11EdgeS004G031082P06LogValue_exact q11EdgeS004G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P06U = N3.frac (5436914341659235725801) (6386789826413462245000) := rfl
  have hBridge5 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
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
  have hInt17 : 0 < (6386789826413462245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6386789826413462244999 rfl
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (5436914341659235725801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5436914341659235725801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P06LogValue.lo = N3.frac (527781143651) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P06LogValue.hi = N3.frac (263890571827) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (527781143651 : Int) * (2199023255552 : Int) = (527781143651 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) = N3.frac (527781143651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (263890571827 : Int) * (1099511627776 : Int) = (263890571827 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) = N3.frac (263890571827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P06AtanValue.lo = N3.frac (403362993735) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P06AtanValue.hi = N3.frac (50420374217) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((527781143651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1671242111901 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1671242111901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5436914341659235725801 : Int) * (-1671242111901 : Int) * (14044699356606124705999738634240000 : Int) = (-9086400206579416178869251794857701 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (-9086400206579416178869251794857701) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (422016206628789804867780608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (403362993735 : Int) * (422016206628789804867780608 : Int) = (292346927162223907932421875 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.lo) = N3.frac (292346927162223907932421875) (422016206628789804867780608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (422016206628789804867780608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9086400206579416178869251794857701 : Int) * 422016206628789804867780608 + (292346927162223907932421875 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (642905529379395477121748205142299 : Int) * 14044699356606124705999738634240000 * 422016206628789804867780608 := rfl
  have hBridge57 : ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.lo)) = N3.frac (642905529379395477121748205142299) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((263890571827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-835621055949 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-835621055949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5436914341659235725801 : Int) * (-835621055949 : Int) * (7022349678303062352999869317120000 : Int) = (-4543200103281552717922137043840149 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4543200103281552717922137043840149) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (685776335771783432910143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (50420374217 : Int) * (685776335771783432910143488 : Int) = (475063756639791607804765625 : Int) * 1277357965282692449 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.hi) = N3.frac (475063756639791607804765625) (685776335771783432910143488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (685776335771783432910143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4543200103281552717922137043840149 : Int) * 685776335771783432910143488 + (475063756639791607804765625 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (321452764709913345998662956159851 : Int) * 7022349678303062352999869317120000 * 685776335771783432910143488 := rfl
  have hBridge77 : ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.hi)) = N3.frac (321452764709913345998662956159851) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (50330881933 : Int) * 14044699356606124705999738634240000 ≤ (642905529379395477121748205142299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12306185962638354438023436014977024 rfl
  have hInt80 : (642905529379395477121748205142299 : Int) * 1099511627776 < ((50330881933 : Int)+1) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738513393967770267976302619262975 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.lo))) = N3.frac (50330881933) 1099511627776 := root129_rdn_cert (50330881933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((50330881938 : Int)-1) * 7022349678303062352999869317120000 < (321452764709913345998662956159851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290989708510762870514366206181375 rfl
  have hInt84 : (321452764709913345998662956159851 : Int) * 1099511627776 ≤ (50330881938 : Int) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6731359969792299482485503110938624 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.hi))) = N3.frac (50330881938) 1099511627776 := root129_rup_cert (50330881938 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P06.g.lo = N3.frac (50330881933) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (50330881933 : Int) * 1099511627776 = (50330881933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.lo))) = q11EdgeS004G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P06.g.hi = N3.frac (25165440969) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (50330881938 : Int) * 549755813888 = (25165440969 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P06AtanValue.hi))) = q11EdgeS004G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P06.l.lo = N3.frac (527781143651) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (527781143651 : Int) * 2199023255552 = (527781143651 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.lo) = q11EdgeS004G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P06.l.hi = N3.frac (263890571827) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (263890571827 : Int) * 1099511627776 = (263890571827 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P06LogValue.hi) = q11EdgeS004G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P06.a.lo = N3.frac (403362993735) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (403362993735 : Int) * 549755813888 = (403362993735 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P06AtanValue.lo = q11EdgeS004G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P06.a.hi = N3.frac (50420374217) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50420374217 : Int) * 68719476736 = (50420374217 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G031082P06AtanValue.hi = q11EdgeS004G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P06_exact : edge (q11EdgeS004G031082X - pinnedEdge 6) q11EdgeS004G031082Y = q11EdgeS004G031082P06 := by
  rw [q11EdgeS004G031082P06U_exact]
  exact q11EdgeS004G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
