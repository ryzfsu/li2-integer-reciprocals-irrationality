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
def q11EdgeS004G031082P04U : Rat := ((7033611798262601287051 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082P04LogArgument : Rat := ((85834017572133050620635255891356841700276601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082P04AtanArgument : Rat := ((7033611798262601287051 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082P04U_exact : q11EdgeS004G031082X - pinnedEdge 4 = q11EdgeS004G031082P04U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (24 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (7033611798262601287051 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 4) = N3.frac (7033611798262601287051) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P04U = N3.frac (7033611798262601287051) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7033611798262601287051 : Int) * 6386789826413462245000 = (7033611798262601287051 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 4) = q11EdgeS004G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P04LogArgument_exact : q11EdgeS004G031082P04U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P04LogArgument := by
  have hBridge1 : q11EdgeS004G031082P04U = N3.frac (7033611798262601287051) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7033611798262601287051 : Int) * (7033611798262601287051 : Int) * (40791084286778503195773189768040440025000000 : Int) = (49471694928658863825612755891356841700276601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082P04U * q11EdgeS004G031082P04U) = N3.frac (49471694928658863825612755891356841700276601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04U ^ 2) = (q11EdgeS004G031082P04U * q11EdgeS004G031082P04U) := pow_two q11EdgeS004G031082P04U
  have hBridge8 : (q11EdgeS004G031082P04U ^ 2) = N3.frac (49471694928658863825612755891356841700276601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49471694928658863825612755891356841700276601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P04U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P04LogArgument = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 = (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P04U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P04AtanArgument_exact : q11EdgeS004G031082P04U / q11EdgeS004G031082Y = q11EdgeS004G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P04U = N3.frac (7033611798262601287051) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7033611798262601287051 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (7033611798262601287051 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P04U / q11EdgeS004G031082Y) = N3.frac (7033611798262601287051) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P04AtanArgument = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7033611798262601287051 : Int) * 6030117962650000000000 = (7033611798262601287051 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P04U / q11EdgeS004G031082Y) = q11EdgeS004G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P04LogK : Int := 1
def q11EdgeS004G031082P04LogDown : Rat := ((578407647341 : Rat) / 549755813888)
def q11EdgeS004G031082P04LogUp : Rat := ((1156815294683 : Rat) / 1099511627776)
def q11EdgeS004G031082P04LogY : Rat := ((28651833453 : Rat) / 1128163461229)
theorem q11EdgeS004G031082P04LogK_exact : logRed q11EdgeS004G031082P04LogArgument = q11EdgeS004G031082P04LogK := by
  have hBridge1 : q11EdgeS004G031082P04LogArgument = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14298327198745429824237475507790549913716599 : Int) * 85834017572133050620635255891356841700276601 + (30087037142746872914766144213120189790516089 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P04LogArgument.num = (85834017572133050620635255891356841700276601 : Int) ∧ q11EdgeS004G031082P04LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-14298327198745429824237475507790549913716599) (30087037142746872914766144213120189790516089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 85834017572133050620635255891356841700276601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (85834017572133050620635255891356841700276601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 85834017572133050620635255891356841700276601 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (85834017572133050620635255891356841700276601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P04LogArgument / pow2z (1 : Int)) = N3.frac (85834017572133050620635255891356841700276601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (85834017572133050620635255891356841700276601 : Int) * 3 ≤ (4 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68826621577828873704279750470252995099170197 rfl
  have hBridge42 : (q11EdgeS004G031082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (81582168573557006391546379536080880050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81582168573557006391546379536080880049999999 rfl
  have hInt45 : (2 : Int) * 81582168573557006391546379536080880050000000 ≤ (85834017572133050620635255891356841700276601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94337715569285139078813008601908765000829803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 85834017572133050620635255891356841700276601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G031082P04LogDown_exact : rdn (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK) = q11EdgeS004G031082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogArgument = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81582168573557006391546379536080880050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85834017572133050620635255891356841700276601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK) = N3.frac (85834017572133050620635255891356841700276601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81582168573557006391546379536080880050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156815294682 : Int) * 81582168573557006391546379536080880050000000 ≤ (85834017572133050620635255891356841700276601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73850042580794743578437120718836180854469376 rfl
  have hInt18 : (85834017572133050620635255891356841700276601 : Int) * 1099511627776 < ((1156815294682 : Int)+1) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7732125992762262813109258817244699195530623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK)) = N3.frac (1156815294682) 1099511627776 := root129_rdn_cert (1156815294682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P04LogDown = N3.frac (578407647341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156815294682 : Int) * 549755813888 = (578407647341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK)) = q11EdgeS004G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P04LogUp_exact : rup (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK) = q11EdgeS004G031082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogArgument = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81582168573557006391546379536080880050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85834017572133050620635255891356841700276601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (85834017572133050620635255891356841700276601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK) = N3.frac (85834017572133050620635255891356841700276601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81582168573557006391546379536080880050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156815294683 : Int)-1) * 81582168573557006391546379536080880050000000 < (85834017572133050620635255891356841700276601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73850042580794743578437120718836180854469375 rfl
  have hInt18 : (85834017572133050620635255891356841700276601 : Int) * 1099511627776 ≤ (1156815294683 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7732125992762262813109258817244699195530624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK)) = N3.frac (1156815294683) 1099511627776 := root129_rup_cert (1156815294683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P04LogUp = N3.frac (1156815294683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156815294683 : Int) * 1099511627776 = (1156815294683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P04LogArgument / pow2z q11EdgeS004G031082P04LogK)) = q11EdgeS004G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P04LogY_exact : logCoordinate q11EdgeS004G031082P04LogDown = q11EdgeS004G031082P04LogY := by
  have hBridge1 : q11EdgeS004G031082P04LogDown = N3.frac (578407647341) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((578407647341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28651833453 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P04LogDown - (1 : Rat)) = N3.frac (28651833453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((578407647341 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128163461229 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P04LogDown + (1 : Rat)) = N3.frac (1128163461229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28651833453 : Int) * 549755813888 * (1128163461229 : Int) = (28651833453 : Int) * 549755813888 * (1128163461229 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P04LogDown - (1 : Rat)) / (q11EdgeS004G031082P04LogDown + (1 : Rat))) = N3.frac (28651833453) (1128163461229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P04LogDown = ((q11EdgeS004G031082P04LogDown - (1 : Rat)) / (q11EdgeS004G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P04LogDown = N3.frac (28651833453) (1128163461229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt23 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28651833453 : Int) * 1128163461229 = (28651833453 : Int) * 1128163461229 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P04LogDown = q11EdgeS004G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P04LogH0 : Rat := ((183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556 : Rat) / 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055)
def q11EdgeS004G031082P04LogH1 : Rat := ((144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567 : Rat) / 432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565)
def q11EdgeS004G031082P04LogH2 : Rat := ((22689504105223528117010354996221807902081511141852560951592675059674749856 : Rat) / 113395251363704378335330587043271611827291757314965043065932859518086486655)
def q11EdgeS004G031082P04LogH3 : Rat := ((2546834334535113274768073437091295437049206062945 : Rat) / 17818896456045100695342358808331284848917917519291)
def q11EdgeS004G031082P04LogH4 : Rat := ((14007669095816137297223732 : Rat) / 126002526729967541232853659)
def q11EdgeS004G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P04LogP1 : Rat := ((820927560218449903209 : Rat) / 1272752795252197386190441)
def q11EdgeS004G031082P04LogP2 : Rat := ((673922059126216692094921440292021468497681 : Rat) / 1619899677822281881394759891666480440810719774481)
def q11EdgeS004G031082P04LogP3 : Rat := ((553241191775879009659287157873110615673669091476628457090958329 : Rat) / 2061731842976443242460556128059483851405304678453909873926051991237936121)
def q11EdgeS004G031082P04LogP4 : Rat := ((454170941776919907049487614333073543040400639810988807669209572424822096679102377761 : Rat) / 2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361)
def q11EdgeS004G031082P04LogP5 : Rat := ((372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049 : Rat) / 3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201)
def q11EdgeS004G031082P04LogP6 : Rat := ((306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241 : Rat) / 4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641)
theorem q11EdgeS004G031082P04LogH6_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 6 0 = q11EdgeS004G031082P04LogH6 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P04LogH5_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 5 1 = q11EdgeS004G031082P04LogH5 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1272752795252197386190441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH6)) = q11EdgeS004G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 5 0 q11EdgeS004G031082P04LogH6 q11EdgeS004G031082P04LogH5 q11EdgeS004G031082P04LogH6_exact hBridge32
theorem q11EdgeS004G031082P04LogH4_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 4 2 = q11EdgeS004G031082P04LogH4 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH4 = N3.frac (14007669095816137297223732) (126002526729967541232853659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14000280747774171248094851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (1 : Int) * (14000280747774171248094851 : Int) = (820927560218449903209 : Int) * 1272752795252197386190441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH5) = N3.frac (820927560218449903209) (14000280747774171248094851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14000280747774171248094851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126002526729967541232853659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14000280747774171248094851 + (820927560218449903209 : Int) * 9) * (126002526729967541232853659 : Int) = (14007669095816137297223732 : Int) * 9 * 14000280747774171248094851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH5)) = N3.frac (14007669095816137297223732) (126002526729967541232853659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126002526729967541232853659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126002526729967541232853659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14007669095816137297223732 : Int) * 126002526729967541232853659 = (14007669095816137297223732 : Int) * 126002526729967541232853659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH5)) = q11EdgeS004G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 4 1 q11EdgeS004G031082P04LogH5 q11EdgeS004G031082P04LogH4 q11EdgeS004G031082P04LogH5_exact hBridge32
theorem q11EdgeS004G031082P04LogH3_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 3 3 = q11EdgeS004G031082P04LogH3 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH3 = N3.frac (2546834334535113274768073437091295437049206062945) (17818896456045100695342358808331284848917917519291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH4 = N3.frac (14007669095816137297223732) (126002526729967541232853659) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126002526729967541232853659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (14007669095816137297223732 : Int) * (17818896456045100695342358808331284848917917519291 : Int) = (1277697957241746862022178758254744346646417332 : Int) * 1272752795252197386190441 * 126002526729967541232853659 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH4) = N3.frac (1277697957241746862022178758254744346646417332) (17818896456045100695342358808331284848917917519291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17818896456045100695342358808331284848917917519291 + (1277697957241746862022178758254744346646417332 : Int) * 7) * (17818896456045100695342358808331284848917917519291 : Int) = (2546834334535113274768073437091295437049206062945 : Int) * 7 * 17818896456045100695342358808331284848917917519291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH4)) = N3.frac (2546834334535113274768073437091295437049206062945) (17818896456045100695342358808331284848917917519291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2546834334535113274768073437091295437049206062945 : Int) * 17818896456045100695342358808331284848917917519291 = (2546834334535113274768073437091295437049206062945 : Int) * 17818896456045100695342358808331284848917917519291 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH4)) = q11EdgeS004G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 3 2 q11EdgeS004G031082P04LogH4 q11EdgeS004G031082P04LogH3 q11EdgeS004G031082P04LogH4_exact hBridge32
theorem q11EdgeS004G031082P04LogH2_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 2 4 = q11EdgeS004G031082P04LogH2 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH2 = N3.frac (22689504105223528117010354996221807902081511141852560951592675059674749856) (113395251363704378335330587043271611827291757314965043065932859518086486655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH3 = N3.frac (2546834334535113274768073437091295437049206062945) (17818896456045100695342358808331284848917917519291) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17818896456045100695342358808331284848917917519291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22679050272740875667066117408654322365458351462993008613186571903617297331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (2546834334535113274768073437091295437049206062945 : Int) * (22679050272740875667066117408654322365458351462993008613186571903617297331 : Int) = (2090766496530489988847517513497107324631935771910467681220631211490505 : Int) * 1272752795252197386190441 * 17818896456045100695342358808331284848917917519291 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH3) = N3.frac (2090766496530489988847517513497107324631935771910467681220631211490505) (22679050272740875667066117408654322365458351462993008613186571903617297331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22679050272740875667066117408654322365458351462993008613186571903617297331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113395251363704378335330587043271611827291757314965043065932859518086486655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22679050272740875667066117408654322365458351462993008613186571903617297331 + (2090766496530489988847517513497107324631935771910467681220631211490505 : Int) * 5) * (113395251363704378335330587043271611827291757314965043065932859518086486655 : Int) = (22689504105223528117010354996221807902081511141852560951592675059674749856 : Int) * 5 * 22679050272740875667066117408654322365458351462993008613186571903617297331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH3)) = N3.frac (22689504105223528117010354996221807902081511141852560951592675059674749856) (113395251363704378335330587043271611827291757314965043065932859518086486655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113395251363704378335330587043271611827291757314965043065932859518086486655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113395251363704378335330587043271611827291757314965043065932859518086486655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22689504105223528117010354996221807902081511141852560951592675059674749856 : Int) * 113395251363704378335330587043271611827291757314965043065932859518086486655 = (22689504105223528117010354996221807902081511141852560951592675059674749856 : Int) * 113395251363704378335330587043271611827291757314965043065932859518086486655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH3)) = q11EdgeS004G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 2 3 q11EdgeS004G031082P04LogH3 q11EdgeS004G031082P04LogH2 q11EdgeS004G031082P04LogH3_exact hBridge32
theorem q11EdgeS004G031082P04LogH1_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 1 5 = q11EdgeS004G031082P04LogH1 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH1 = N3.frac (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567) (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH2 = N3.frac (22689504105223528117010354996221807902081511141852560951592675059674749856) (113395251363704378335330587043271611827291757314965043065932859518086486655) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113395251363704378335330587043271611827291757314965043065932859518086486655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (22689504105223528117010354996221807902081511141852560951592675059674749856 : Int) * (144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855 : Int) = (18626439247667654167334993090252580055219877359698534200308399859435839594075768765064486687904 : Int) * 1272752795252197386190441 * 113395251363704378335330587043271611827291757314965043065932859518086486655 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH2) = N3.frac (18626439247667654167334993090252580055219877359698534200308399859435839594075768765064486687904) (144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855 + (18626439247667654167334993090252580055219877359698534200308399859435839594075768765064486687904 : Int) * 3) * (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 : Int) = (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567 : Int) * 3 * 144324123141480295080363736466195360910057903121040807571643248331411879530367402080798792435064855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH2)) = N3.frac (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567) (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567 : Int) * 432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 = (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567 : Int) * 432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH2)) = q11EdgeS004G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 1 4 q11EdgeS004G031082P04LogH2 q11EdgeS004G031082P04LogH1 q11EdgeS004G031082P04LogH2_exact hBridge32
theorem q11EdgeS004G031082P04LogH0_exact : hsum (q11EdgeS004G031082P04LogY ^ 2) 0 6 = q11EdgeS004G031082P04LogH0 := by
  have hBridge1 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt2 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge6 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge8 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P04LogH0 = N3.frac (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556) (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P04LogH1 = N3.frac (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567) (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565) := rfl
  have hInt19 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (820927560218449903209 : Int) * (144380002459223298042865741445466118650223562753119903174244173530990187049149629387093985895128567 : Int) * (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) = (39508507721061326373338353319733051399314205398818617169966234877399150069259670483488967732310404535394455561920290501 : Int) * 1272752795252197386190441 * 432972369424440885241091209398586082730173709363122422714929744994235638591102206242396377305194565 := rfl
  have hBridge23 : ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH1) = N3.frac (39508507721061326373338353319733051399314205398818617169966234877399150069259670483488967732310404535394455561920290501) (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 + (39508507721061326373338353319733051399314205398818617169966234877399150069259670483488967732310404535394455561920290501 : Int) * 1) * (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) = (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556 : Int) * 1 * 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH1)) = N3.frac (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556) (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556 : Int) * 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 = (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556 : Int) * 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P04LogY ^ 2) * q11EdgeS004G031082P04LogH1)) = q11EdgeS004G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 0 5 q11EdgeS004G031082P04LogH1 q11EdgeS004G031082P04LogH0 q11EdgeS004G031082P04LogH1_exact hBridge32
theorem q11EdgeS004G031082P04LogP0_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P04LogP0 := by
  have hBridge1 : q11EdgeS004G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P04LogP1_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P04LogP1 := by
  have hBridge1 : q11EdgeS004G031082P04LogP1 = N3.frac (820927560218449903209) (1272752795252197386190441) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (820927560218449903209 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP0 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (820927560218449903209 : Int) * 1272752795252197386190441 = (820927560218449903209 : Int) * 1272752795252197386190441 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP0 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 0 q11EdgeS004G031082P04LogP0 q11EdgeS004G031082P04LogP1 q11EdgeS004G031082P04LogP0_exact hBridge19
theorem q11EdgeS004G031082P04LogP2_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P04LogP2 := by
  have hBridge1 : q11EdgeS004G031082P04LogP2 = N3.frac (673922059126216692094921440292021468497681) (1619899677822281881394759891666480440810719774481) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP1 = N3.frac (820927560218449903209) (1272752795252197386190441) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1619899677822281881394759891666480440810719774481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (820927560218449903209 : Int) * (820927560218449903209 : Int) * (1619899677822281881394759891666480440810719774481 : Int) = (673922059126216692094921440292021468497681 : Int) * 1272752795252197386190441 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP1 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (673922059126216692094921440292021468497681) (1619899677822281881394759891666480440810719774481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1619899677822281881394759891666480440810719774481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1619899677822281881394759891666480440810719774481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (673922059126216692094921440292021468497681 : Int) * 1619899677822281881394759891666480440810719774481 = (673922059126216692094921440292021468497681 : Int) * 1619899677822281881394759891666480440810719774481 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP1 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 1 q11EdgeS004G031082P04LogP1 q11EdgeS004G031082P04LogP2 q11EdgeS004G031082P04LogP1_exact hBridge19
theorem q11EdgeS004G031082P04LogP3_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P04LogP3 := by
  have hBridge1 : q11EdgeS004G031082P04LogP3 = N3.frac (553241191775879009659287157873110615673669091476628457090958329) (2061731842976443242460556128059483851405304678453909873926051991237936121) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP2 = N3.frac (673922059126216692094921440292021468497681) (1619899677822281881394759891666480440810719774481) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (1619899677822281881394759891666480440810719774481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2061731842976443242460556128059483851405304678453909873926051991237936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673922059126216692094921440292021468497681 : Int) * (820927560218449903209 : Int) * (2061731842976443242460556128059483851405304678453909873926051991237936121 : Int) = (553241191775879009659287157873110615673669091476628457090958329 : Int) * 1619899677822281881394759891666480440810719774481 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP2 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (553241191775879009659287157873110615673669091476628457090958329) (2061731842976443242460556128059483851405304678453909873926051991237936121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2061731842976443242460556128059483851405304678453909873926051991237936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2061731842976443242460556128059483851405304678453909873926051991237936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553241191775879009659287157873110615673669091476628457090958329 : Int) * 2061731842976443242460556128059483851405304678453909873926051991237936121 = (553241191775879009659287157873110615673669091476628457090958329 : Int) * 2061731842976443242460556128059483851405304678453909873926051991237936121 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP2 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 2 q11EdgeS004G031082P04LogP2 q11EdgeS004G031082P04LogP3 q11EdgeS004G031082P04LogP2_exact hBridge19
theorem q11EdgeS004G031082P04LogP4_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P04LogP4 := by
  have hBridge1 : q11EdgeS004G031082P04LogP4 = N3.frac (454170941776919907049487614333073543040400639810988807669209572424822096679102377761) (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP3 = N3.frac (553241191775879009659287157873110615673669091476628457090958329) (2061731842976443242460556128059483851405304678453909873926051991237936121) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (2061731842976443242460556128059483851405304678453909873926051991237936121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553241191775879009659287157873110615673669091476628457090958329 : Int) * (820927560218449903209 : Int) * (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 : Int) = (454170941776919907049487614333073543040400639810988807669209572424822096679102377761 : Int) * 2061731842976443242460556128059483851405304678453909873926051991237936121 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP3 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (454170941776919907049487614333073543040400639810988807669209572424822096679102377761) (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (454170941776919907049487614333073543040400639810988807669209572424822096679102377761 : Int) * 2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 = (454170941776919907049487614333073543040400639810988807669209572424822096679102377761 : Int) * 2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP3 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 3 q11EdgeS004G031082P04LogP3 q11EdgeS004G031082P04LogP4 q11EdgeS004G031082P04LogP3_exact hBridge19
theorem q11EdgeS004G031082P04LogP5_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P04LogP5 := by
  have hBridge1 : q11EdgeS004G031082P04LogP5 = N3.frac (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049) (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP4 = N3.frac (454170941776919907049487614333073543040400639810988807669209572424822096679102377761) (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454170941776919907049487614333073543040400639810988807669209572424822096679102377761 : Int) * (820927560218449903209 : Int) * (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 : Int) = (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049 : Int) * 2624074966208732637824795208476279289273780056746196501302604515116579627824861856014523498819361 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP4 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049) (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049 : Int) * 3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 = (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049 : Int) * 3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP4 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 4 q11EdgeS004G031082P04LogP4 q11EdgeS004G031082P04LogP5 q11EdgeS004G031082P04LogP4_exact hBridge19
theorem q11EdgeS004G031082P04LogP6_exact : (q11EdgeS004G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P04LogP6 := by
  have hBridge1 : q11EdgeS004G031082P04LogP6 = N3.frac (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241) (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641) := rfl
  have hBridge2 : q11EdgeS004G031082P04LogP5 = N3.frac (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049) (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201) := rfl
  have hBridge3 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hInt4 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge8 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge10 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge9.trans hBridge8
  have hInt11 : (3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372841443155042521881071194649776937112815315227128118410485678509273635246598280414130347914892204135049 : Int) * (820927560218449903209 : Int) * (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 : Int) = (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241 : Int) * 3339798748193479865844842984162847486466851591497196475431021408251911333762920871592971910516086634023073800029003928201 * 1272752795252197386190441 := rfl
  have hBridge15 : (q11EdgeS004G031082P04LogP5 * (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241) (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241 : Int) * 4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 = (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241 : Int) * 4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 := rfl
  have hBridge19 : (q11EdgeS004G031082P04LogP5 * (q11EdgeS004G031082P04LogY ^ 2)) = q11EdgeS004G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04LogY ^ 2) 5 q11EdgeS004G031082P04LogP5 q11EdgeS004G031082P04LogP6 q11EdgeS004G031082P04LogP5_exact hBridge19
def q11EdgeS004G031082P04LogPositive : QI := ⟨((408991864669 : Rat) / 549755813888), ((204495932335 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082P04LogPositive_exact : logPos q11EdgeS004G031082P04LogArgument q11EdgeS004G031082P04LogK = q11EdgeS004G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P04LogArgument q11EdgeS004G031082P04LogK q11EdgeS004G031082P04LogDown q11EdgeS004G031082P04LogUp q11EdgeS004G031082P04LogY q11EdgeS004G031082P04LogH0 q11EdgeS004G031082P04LogP6 q11EdgeS004G031082P04LogPositive
    q11EdgeS004G031082P04LogDown_exact q11EdgeS004G031082P04LogUp_exact q11EdgeS004G031082P04LogY_exact q11EdgeS004G031082P04LogH0_exact q11EdgeS004G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04LogDown = N3.frac (578407647341) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082P04LogUp = N3.frac (1156815294683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P04LogY = N3.frac (28651833453) (1128163461229) := rfl
  have hBridge7 : q11EdgeS004G031082P04LogH0 = N3.frac (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556) (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055) := rfl
  have hBridge8 : q11EdgeS004G031082P04LogP6 = N3.frac (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241) (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (578407647341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578407647340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128163461229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128163461228 rfl
  have hInt15 : (0 : Int) * 1128163461229 ≤ (28651833453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28651833453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28651833453 : Int) * (183728439658362453947839702482276344807076151737744624765876143688732522507029907608096944046117075275804453457157136341556 : Int) * (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) = (5264156653670961249221885504663252515733947315478015522637862386595461307535994934477171235087606392141813241050156341308676234872868 : Int) * 1128163461229 * 183688931150641392621466364128956611755676837532345806148706177453855123356960647937613455078384764871269059001595216051055 := rfl
  have hBridge21 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0) = N3.frac (5264156653670961249221885504663252515733947315478015522637862386595461307535994934477171235087606392141813241050156341308676234872868) (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5264156653670961249221885504663252515733947315478015522637862386595461307535994934477171235087606392141813241050156341308676234872868 : Int) * (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) = (10528313307341922498443771009326505031467894630956031045275724773190922615071989868954342470175212784283626482100312682617352469745736 : Int) * 1 * 207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) = N3.frac (10528313307341922498443771009326505031467894630956031045275724773190922615071989868954342470175212784283626482100312682617352469745736) (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4795527511852028122118332469414416593187091528510762284426471908560575759360782041442838741571824822596178292566076654716418297480066577113607354875189101789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28651833453 : Int) * (306075816277594936353597300495325702608778692025772117578970047791375330156351441669082781238696159741525383013410123614472241 : Int) * (4795527511852028122118332469414416593187091528510762284426471908560575759360782041442838741571824822596178292566076654716418297480066577113607354875189101789 : Int) = (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 1128163461229 * 4250738192343041214726751402243819454877077315078822233964747788425890630587665422571475535319572741425629397138937761406191784222347419676526641 := rfl
  have hBridge31 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) = N3.frac (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173) (4795527511852028122118332469414416593187091528510762284426471908560575759360782041442838741571824822596178292566076654716418297480066577113607354875189101789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128163461229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28651833453 : Int) * (28651833453 : Int) * (1272752795252197386190441 : Int) = (820927560218449903209 : Int) * 1128163461229 * 1128163461229 := rfl
  have hBridge36 : (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) = N3.frac (820927560218449903209) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082P04LogY ^ 2) = (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogY) := pow_two q11EdgeS004G031082P04LogY
  have hBridge38 : (q11EdgeS004G031082P04LogY ^ 2) = N3.frac (820927560218449903209) (1272752795252197386190441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1272752795252197386190441 - (820927560218449903209 : Int) * 1) * (1272752795252197386190441 : Int) = (1271931867691978936287232 : Int) * 1 * 1272752795252197386190441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2)) = N3.frac (1271931867691978936287232) (1272752795252197386190441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4795527511852028122118332469414416593187091528510762284426471908560575759360782041442838741571824822596178292566076654716418297480066577113607354875189101789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1272752795252197386190441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4792434389043772916864012711694118355889874507382232152401356793076941231777777277434034014944409858668572505438670764168998765134071830357249489811672137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1271931867691978936287232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 1272752795252197386190441 * (4792434389043772916864012711694118355889874507382232152401356793076941231777777277434034014944409858668572505438670764168998765134071830357249489811672137728 : Int) = (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 4795527511852028122118332469414416593187091528510762284426471908560575759360782041442838741571824822596178292566076654716418297480066577113607354875189101789 * (1271931867691978936287232 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))) = N3.frac (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173) (4792434389043772916864012711694118355889874507382232152401356793076941231777777277434034014944409858668572505438670764168998765134071830357249489811672137728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4792434389043772916864012711694118355889874507382232152401356793076941231777777277434034014944409858668572505438670764168998765134071830357249489811672137728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * (2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 : Int) = (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 1 * 4792434389043772916864012711694118355889874507382232152401356793076941231777777277434034014944409858668572505438670764168998765134071830357249489811672137728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2)))) = N3.frac (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173) (2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G031082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G031082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1156815294683 : Int) * 549755813888 - (578407647341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156815294682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578407647341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1156815294682 : Int) = (1 : Int) * 1099511627776 * (578407647341 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) / q11EdgeS004G031082P04LogDown) = N3.frac (1) (1156815294682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10528313307341922498443771009326505031467894630956031045275724773190922615071989868954342470175212784283626482100312682617352469745736 : Int) * 2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 - (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595) * (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) = (6695648604326863666581701798328859470348160342250690096220052329856086052496377587603938671950859823857400000369356895294742011141152220680912929574149321861 : Int) * 207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 * 2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) = N3.frac (6695648604326863666581701798328859470348160342250690096220052329856086052496377587603938671950859823857400000369356895294742011141152220680912929574149321861) (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6695648604326863666581701798328859470348160342250690096220052329856086052496377587603938671950859823857400000369356895294742011141152220680912929574149321861 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) * (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Int) = (9350477617825773531087791611545403701210790534789686103344332523369396461707801943648075016417867492245800408996251791929974149859449282965795087901707011947814575157377909 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogK : Rat) * L2.lo)) = N3.frac (9350477617825773531087791611545403701210790534789686103344332523369396461707801943648075016417867492245800408996251791929974149859449282965795087901707011947814575157377909) (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10528313307341922498443771009326505031467894630956031045275724773190922615071989868954342470175212784283626482100312682617352469745736 : Int) * 2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 + (8769633311976676531799404971222466436136934699657601896603783384593936449452669956839004187321155407784868802272262127386001029623678173 : Int) * 207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595) * (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) = (6695648604326863667546361462646293888846094889085161404195115146818422261122793759909271681390653519109690460974683990151077579391101054693373042832753920891 : Int) * 207231140356363071103190235161125738822648731520075939908466631436475078395903486266844495939112063839792232220973477972566265977046595 * 2396217194521886458432006355847059177944937253691116076200678396538470615888888638717017007472204929334286252719335382084499382567035915178624744905836068864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) = N3.frac (6695648604326863667546361462646293888846094889085161404195115146818422261122793759909271681390653519109690460974683990151077579391101054693373042832753920891) (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156815294682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6695648604326863667546361462646293888846094889085161404195115146818422261122793759909271681390653519109690460974683990151077579391101054693373042832753920891 : Int) * 1156815294682 + (1 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) * (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) = (6695648604440790191775912205160255450610393684449911976479865294574367914310242843202640207968379245724230124522968383216539151637571262381597377193478032251 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 * 1156815294682 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) / q11EdgeS004G031082P04LogDown)) = N3.frac (6695648604440790191775912205160255450610393684449911976479865294574367914310242843202640207968379245724230124522968383216539151637571262381597377193478032251) (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6695648604440790191775912205160255450610393684449911976479865294574367914310242843202640207968379245724230124522968383216539151637571262381597377193478032251 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520) * (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Int) = (9350477617836638411203873073693125920246510758385382565503182670013158406097612750629001284031412747620352759952651972654612410166378154856371633012458706219362308556752011 : Int) * 131791945698703755213760349571588254786971548953011384191037311809615883873888875129435935410971271113385743899563446014647466041186975334824360969820983787520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) / q11EdgeS004G031082P04LogDown)) + ((q11EdgeS004G031082P04LogK : Rat) * L2.hi)) = N3.frac (9350477617836638411203873073693125920246510758385382565503182670013158406097612750629001284031412747620352759952651972654612410166378154856371633012458706219362308556752011) (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (817983729338 : Int) * 12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 ≤ (9350477617825773531087791611545403701210790534789686103344332523369396461707801943648075016417867492245800408996251791929974149859449282965795087901707011947814575157377909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2525821434694873148677638651861507824894775339862285279556637482766478729973706208411990124240456189167142003195467216663697505796885263369974169407707897106476100573200384 rfl
  have hInt114 : (9350477617825773531087791611545403701210790534789686103344332523369396461707801943648075016417867492245800408996251791929974149859449282965795087901707011947814575157377909 : Int) * 1099511627776 < ((817983729338 : Int)+1) * 12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10042837937511219229343634920258038568210879276780798692519522167045827089908579398872168144780699274374436661542562836918252304344389697607996046372644102893523899426799615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogK : Rat) * L2.lo))) = N3.frac (817983729338) 1099511627776 := root129_rdn_cert (817983729338 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((817983729340 : Int)-1) * 12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 < (9350477617836638411203873073693125920246510758385382565503182670013158406097612750629001284031412747620352759952651972654612410166378154856371633012458706219362308556752011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903224084512605051316551102389517566016021539900913128219476505237844362365805289133166498334968693024756452265029981921920999514797972240893521086698809935576890171457535 rfl
  have hInt118 : (9350477617836638411203873073693125920246510758385382565503182670013158406097612750629001284031412747620352759952651972654612410166378154856371633012458706219362308556752011 : Int) * 1099511627776 ≤ (817983729340 : Int) * 12568659372206092378021273572119546393105654616643083972076159649812305819882285607284158269021155463541578664738030053581949810141274960977970215780352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10665435287693487326704722469730028827089633076742170843856683144574461457516480318150991770686186770516822212473000071660028810626476988737076694693653190064423109828542464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) / q11EdgeS004G031082P04LogDown)) + ((q11EdgeS004G031082P04LogK : Rat) * L2.hi))) = N3.frac (817983729340) 1099511627776 := root129_rup_cert (817983729340 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082P04LogPositive.lo = N3.frac (408991864669) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G031082P04LogPositive.hi = N3.frac (204495932335) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (817983729338 : Int) * 549755813888 = (408991864669 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogK : Rat) * L2.lo))) = q11EdgeS004G031082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (817983729340 : Int) * 274877906944 = (204495932335 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P04LogY * q11EdgeS004G031082P04LogP6) / ((1 : Rat) - (q11EdgeS004G031082P04LogY ^ 2))))) + ((q11EdgeS004G031082P04LogUp - q11EdgeS004G031082P04LogDown) / q11EdgeS004G031082P04LogDown)) + ((q11EdgeS004G031082P04LogK : Rat) * L2.hi))) = q11EdgeS004G031082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082P04LogValue : QI := ⟨((408991864669 : Rat) / 549755813888), ((204495932335 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082P04LogValue_exact : logI q11EdgeS004G031082P04LogArgument = q11EdgeS004G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P04LogArgument q11EdgeS004G031082P04LogK q11EdgeS004G031082P04LogPositive q11EdgeS004G031082P04LogValue q11EdgeS004G031082P04LogK_exact q11EdgeS004G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04LogArgument = N3.frac (85834017572133050620635255891356841700276601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (85834017572133050620635255891356841700276601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85834017572133050620635255891356841700276600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P04LogPositive.lo = N3.frac (408991864669) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G031082P04LogPositive.hi = N3.frac (204495932335) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G031082P04LogValue.lo = N3.frac (408991864669) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G031082P04LogValue.hi = N3.frac (204495932335) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (408991864669 : Int) * 549755813888 = (408991864669 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G031082P04LogPositive.lo = q11EdgeS004G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204495932335 : Int) * 274877906944 = (204495932335 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G031082P04LogPositive.hi = q11EdgeS004G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P04AtanMagnitude : Rat := ((7033611798262601287051 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P04AtanReduced : Rat := ((6030117962650000000000 : Rat) / 7033611798262601287051)
def q11EdgeS004G031082P04AtanRatio : Rat := ((3019636455812196138847 : Rat) / 46224801081000405148204)
def q11EdgeS004G031082P04AtanDown : Rat := ((71825628605 : Rat) / 1099511627776)
def q11EdgeS004G031082P04AtanUp : Rat := ((35912814303 : Rat) / 549755813888)
def q11EdgeS004G031082P04AtanIndex : Nat := 3
theorem q11EdgeS004G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P04AtanArgument = q11EdgeS004G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P04AtanArgument = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (7033611798262601287051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7033611798262601287051 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P04AtanMagnitude = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7033611798262601287051 : Int) * 6030117962650000000000 = (7033611798262601287051 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P04AtanArgument = q11EdgeS004G031082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P04AtanMagnitude = q11EdgeS004G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P04AtanMagnitude = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (7033611798262601287051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003493835612601287050 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (7033611798262601287051 : Int) = (6030117962650000000000 : Int) * 1 * (7033611798262601287051 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P04AtanMagnitude) = N3.frac (6030117962650000000000) (7033611798262601287051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P04AtanReduced = N3.frac (6030117962650000000000) (7033611798262601287051) := rfl
  have hInt14 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 7033611798262601287051 = (6030117962650000000000 : Int) * 7033611798262601287051 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P04AtanMagnitude) = q11EdgeS004G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P04AtanIndex_exact : atIdx q11EdgeS004G031082P04AtanReduced = q11EdgeS004G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P04AtanReduced = N3.frac (6030117962650000000000) (7033611798262601287051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7033611798262601287051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7033611798262601287050 rfl
  have hInt12 : (1 : Int) * 7033611798262601287051 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41207331902937398712949 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7033611798262601287051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7033611798262601287050 rfl
  have hInt24 : (3 : Int) * 7033611798262601287051 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27140108306412196138847 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7033611798262601287051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7033611798262601287050 rfl
  have hInt36 : (5 : Int) * 7033611798262601287051 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13072884709886993564745 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P04AtanIndex]
theorem q11EdgeS004G031082P04AtanRatio_exact : (q11EdgeS004G031082P04AtanReduced - (q11EdgeS004G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P04AtanReduced * ((q11EdgeS004G031082P04AtanIndex : Rat) / 4)) = q11EdgeS004G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P04AtanReduced = N3.frac (6030117962650000000000) (7033611798262601287051) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28134447193050405148204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (3 : Int) * 7033611798262601287051) * (28134447193050405148204 : Int) = (3019636455812196138847 : Int) * 7033611798262601287051 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P04AtanReduced - ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3019636455812196138847) (28134447193050405148204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (3 : Int) * (7033611798262601287051 : Int) = (4522588471987500000000 : Int) * 7033611798262601287051 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P04AtanReduced * ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4522588471987500000000) (7033611798262601287051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7033611798262601287051 + (4522588471987500000000 : Int) * 1) * (7033611798262601287051 : Int) = (11556200270250101287051 : Int) * 1 * 7033611798262601287051 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P04AtanReduced * ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11556200270250101287051) (7033611798262601287051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28134447193050405148204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7033611798262601287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46224801081000405148204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11556200270250101287051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3019636455812196138847 : Int) * 7033611798262601287051 * (46224801081000405148204 : Int) = (3019636455812196138847 : Int) * 28134447193050405148204 * (11556200270250101287051 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P04AtanReduced - ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P04AtanReduced * ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3019636455812196138847) (46224801081000405148204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P04AtanRatio = N3.frac (3019636455812196138847) (46224801081000405148204) := rfl
  have hInt35 : (46224801081000405148204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46224801081000405148204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3019636455812196138847 : Int) * 46224801081000405148204 = (3019636455812196138847 : Int) * 46224801081000405148204 := rfl
  have hBridge38 : ((q11EdgeS004G031082P04AtanReduced - ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P04AtanReduced * ((q11EdgeS004G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P04AtanDown_exact : rdn q11EdgeS004G031082P04AtanRatio = q11EdgeS004G031082P04AtanDown := by
  have hBridge1 : q11EdgeS004G031082P04AtanRatio = N3.frac (3019636455812196138847) (46224801081000405148204) := rfl
  have hInt2 : 0 < (46224801081000405148204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71825628605 : Int) * 46224801081000405148204 ≤ (3019636455812196138847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37881650747616591038852 rfl
  have hInt4 : (3019636455812196138847 : Int) * 1099511627776 < ((71825628605 : Int)+1) * 46224801081000405148204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8343150333383814109351 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P04AtanRatio) = N3.frac (71825628605) 1099511627776 := root129_rdn_cert (71825628605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71825628605 : Int) * 1099511627776 = (71825628605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P04AtanRatio) = q11EdgeS004G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P04AtanUp_exact : rup q11EdgeS004G031082P04AtanRatio = q11EdgeS004G031082P04AtanUp := by
  have hBridge1 : q11EdgeS004G031082P04AtanRatio = N3.frac (3019636455812196138847) (46224801081000405148204) := rfl
  have hInt2 : 0 < (46224801081000405148204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71825628606 : Int)-1) * 46224801081000405148204 < (3019636455812196138847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37881650747616591038851 rfl
  have hInt4 : (3019636455812196138847 : Int) * 1099511627776 ≤ (71825628606 : Int) * 46224801081000405148204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8343150333383814109352 rfl
  have hBridge5 : (rup q11EdgeS004G031082P04AtanRatio) = N3.frac (71825628606) 1099511627776 := root129_rup_cert (71825628606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P04AtanUp = N3.frac (35912814303) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71825628606 : Int) * 549755813888 = (35912814303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P04AtanRatio) = q11EdgeS004G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P04AtanH0 : Rat := ((1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G031082P04AtanH1 : Rat := ((492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G031082P04AtanH2 : Rat := ((1220705173151099964127255099084565787593959016389508147527092319982331584893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082P04AtanH3 : Rat := ((144210108848623382346105880656845189028796521513199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082P04AtanH4 : Rat := ((13251753727440390373553711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P04AtanP1 : Rat := ((5158920924503394246025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082P04AtanP2 : Rat := ((26614465105278955993932558421131078228300625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082P04AtanP3 : Rat := ((137301920926089037529004464983490357939765486827208185938911265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082P04AtanP4 : Rat := ((708329752840111190157775152091684853846928344453876302551031448228560680768675375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P04AtanP5 : Rat := ((3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082P04AtanP6 : Rat := ((18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082P04AtanH6_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 6 0 = q11EdgeS004G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P04AtanH5_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 5 1 = q11EdgeS004G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5158920924503394246025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH6)) = q11EdgeS004G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 5 0 q11EdgeS004G031082P04AtanH6 q11EdgeS004G031082P04AtanH5 q11EdgeS004G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6472305aa5a894e9 : q11EdgeS004G031082P04AtanH4 = N3.frac (13251753727440390373553711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanH4_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 4 2 = q11EdgeS004G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH4 = N3.frac (13251753727440390373553711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6472305aa5a894e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5158920924503394246025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5158920924503394246025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH5) = N3.frac (-5158920924503394246025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5158920924503394246025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251753727440390373553711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH5)) = N3.frac (13251753727440390373553711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251753727440390373553711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251753727440390373553711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH5)) = q11EdgeS004G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 4 1 q11EdgeS004G031082P04AtanH5 q11EdgeS004G031082P04AtanH4 q11EdgeS004G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26eecd2ad9d07d7b : q11EdgeS004G031082P04AtanH3 = N3.frac (144210108848623382346105880656845189028796521513199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanH3_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 3 3 = q11EdgeS004G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH3 = N3.frac (144210108848623382346105880656845189028796521513199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26eecd2ad9d07d7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH4 = N3.frac (13251753727440390373553711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6472305aa5a894e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5158920924503394246025 : Int) * (13251753727440390373553711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-68364749590858079436988254580975702448685748775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH4) = N3.frac (-68364749590858079436988254580975702448685748775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-68364749590858079436988254580975702448685748775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144210108848623382346105880656845189028796521513199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH4)) = N3.frac (144210108848623382346105880656845189028796521513199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144210108848623382346105880656845189028796521513199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144210108848623382346105880656845189028796521513199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH4)) = q11EdgeS004G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 3 2 q11EdgeS004G031082P04AtanH4 q11EdgeS004G031082P04AtanH3 q11EdgeS004G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_349fbf622efa8473 : q11EdgeS004G031082P04AtanH2 = N3.frac (1220705173151099964127255099084565787593959016389508147527092319982331584893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanH2_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 2 4 = q11EdgeS004G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH2 = N3.frac (1220705173151099964127255099084565787593959016389508147527092319982331584893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_349fbf622efa8473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH3 = N3.frac (144210108848623382346105880656845189028796521513199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_26eecd2ad9d07d7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5158920924503394246025 : Int) * (144210108848623382346105880656845189028796521513199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-743968548064075254794013786055348774897464829059158090236155502690783975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH3) = N3.frac (-743968548064075254794013786055348774897464829059158090236155502690783975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-743968548064075254794013786055348774897464829059158090236155502690783975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220705173151099964127255099084565787593959016389508147527092319982331584893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH3)) = N3.frac (1220705173151099964127255099084565787593959016389508147527092319982331584893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220705173151099964127255099084565787593959016389508147527092319982331584893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220705173151099964127255099084565787593959016389508147527092319982331584893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH3)) = q11EdgeS004G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 2 3 q11EdgeS004G031082P04AtanH3 q11EdgeS004G031082P04AtanH2 q11EdgeS004G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b996aa522507889 : q11EdgeS004G031082P04AtanH1 = N3.frac (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanH1_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 1 5 = q11EdgeS004G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH1 = N3.frac (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b996aa522507889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH2 = N3.frac (1220705173151099964127255099084565787593959016389508147527092319982331584893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_349fbf622efa8473
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5158920924503394246025 : Int) * (1220705173151099964127255099084565787593959016389508147527092319982331584893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1259504292083749715761792153838860762965905289602132762849228499616309766057730770126151003060065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH2) = N3.frac (-1259504292083749715761792153838860762965905289602132762849228499616309766057730770126151003060065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1259504292083749715761792153838860762965905289602132762849228499616309766057730770126151003060065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH2)) = N3.frac (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH2)) = q11EdgeS004G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 1 4 q11EdgeS004G031082P04AtanH2 q11EdgeS004G031082P04AtanH1 q11EdgeS004G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b50cd6dedb364418 : q11EdgeS004G031082P04AtanH0 = N3.frac (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanH0_exact : hsum (-q11EdgeS004G031082P04AtanDown ^ 2) 0 6 = q11EdgeS004G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge8 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (-5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P04AtanH0 = N3.frac (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b50cd6dedb364418
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P04AtanH1 = N3.frac (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b996aa522507889
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5158920924503394246025 : Int) * (492153501005646479317488221971327677710258839374784657094917382907316446889270236285178091079288991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2538980994405631904865224716175161624695857071395701592335795645586908873374685718299935432392572540754455144117528010775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH1) = N3.frac (-2538980994405631904865224716175161624695857071395701592335795645586908873374685718299935432392572540754455144117528010775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2538980994405631904865224716175161624695857071395701592335795645586908873374685718299935432392572540754455144117528010775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH1)) = N3.frac (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P04AtanDown ^ 2)) * q11EdgeS004G031082P04AtanH1)) = q11EdgeS004G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P04AtanDown ^ 2) 0 5 q11EdgeS004G031082P04AtanH1 q11EdgeS004G031082P04AtanH0 q11EdgeS004G031082P04AtanH1_exact hBridge33
theorem q11EdgeS004G031082P04AtanP0_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_795a0cf8dbb0c91e : q11EdgeS004G031082P04AtanP1 = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP1_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP1 = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_795a0cf8dbb0c91e
  have hBridge2 : q11EdgeS004G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP0 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5158920924503394246025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5158920924503394246025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP0 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 0 q11EdgeS004G031082P04AtanP0 q11EdgeS004G031082P04AtanP1 q11EdgeS004G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f34a2b2ee3a08095 : q11EdgeS004G031082P04AtanP2 = N3.frac (26614465105278955993932558421131078228300625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP2_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP2 = N3.frac (26614465105278955993932558421131078228300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f34a2b2ee3a08095
  have hBridge2 : q11EdgeS004G031082P04AtanP1 = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_795a0cf8dbb0c91e
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5158920924503394246025 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26614465105278955993932558421131078228300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP1 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (26614465105278955993932558421131078228300625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26614465105278955993932558421131078228300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26614465105278955993932558421131078228300625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP1 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 1 q11EdgeS004G031082P04AtanP1 q11EdgeS004G031082P04AtanP2 q11EdgeS004G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a60cb6aed6f5869e : q11EdgeS004G031082P04AtanP3 = N3.frac (137301920926089037529004464983490357939765486827208185938911265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP3_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP3 = N3.frac (137301920926089037529004464983490357939765486827208185938911265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a60cb6aed6f5869e
  have hBridge2 : q11EdgeS004G031082P04AtanP2 = N3.frac (26614465105278955993932558421131078228300625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f34a2b2ee3a08095
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26614465105278955993932558421131078228300625 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (137301920926089037529004464983490357939765486827208185938911265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP2 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (137301920926089037529004464983490357939765486827208185938911265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137301920926089037529004464983490357939765486827208185938911265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (137301920926089037529004464983490357939765486827208185938911265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP2 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 2 q11EdgeS004G031082P04AtanP2 q11EdgeS004G031082P04AtanP3 q11EdgeS004G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36d9088706fbd326 : q11EdgeS004G031082P04AtanP4 = N3.frac (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP4_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP4 = N3.frac (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36d9088706fbd326
  have hBridge2 : q11EdgeS004G031082P04AtanP3 = N3.frac (137301920926089037529004464983490357939765486827208185938911265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a60cb6aed6f5869e
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137301920926089037529004464983490357939765486827208185938911265625 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP3 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP3 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 3 q11EdgeS004G031082P04AtanP3 q11EdgeS004G031082P04AtanP4 q11EdgeS004G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b2114f0372a39f99 : q11EdgeS004G031082P04AtanP5 = N3.frac (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP5_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP5 = N3.frac (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2114f0372a39f99
  have hBridge2 : q11EdgeS004G031082P04AtanP4 = N3.frac (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36d9088706fbd326
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (708329752840111190157775152091684853846928344453876302551031448228560680768675375390625 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP4 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP4 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 4 q11EdgeS004G031082P04AtanP4 q11EdgeS004G031082P04AtanP5 q11EdgeS004G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64fec873934fe9c7 : q11EdgeS004G031082P04AtanP6 = N3.frac (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanP6_exact : (q11EdgeS004G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P04AtanP6 = N3.frac (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64fec873934fe9c7
  have hBridge2 : q11EdgeS004G031082P04AtanP5 = N3.frac (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2114f0372a39f99
  have hBridge3 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71825628605 : Int) * (71825628605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5158920924503394246025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P04AtanDown ^ 2) = (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanDown) := pow_two q11EdgeS004G031082P04AtanDown
  have hBridge10 : (q11EdgeS004G031082P04AtanDown ^ 2) = N3.frac (5158920924503394246025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3654217183375167167259511468359713982403473928005968624856831267759635690388283923632758043970247511728515625 : Int) * (5158920924503394246025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P04AtanP5 * (q11EdgeS004G031082P04AtanDown ^ 2)) = N3.frac (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P04AtanP5 * (q11EdgeS004G031082P04AtanDown ^ 2)) = q11EdgeS004G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P04AtanDown ^ 2) 5 q11EdgeS004G031082P04AtanP5 q11EdgeS004G031082P04AtanP6 q11EdgeS004G031082P04AtanP5_exact hBridge19
def q11EdgeS004G031082P04AtanSeries : QI := ⟨((2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695 : Rat) / (9009 * 2 ^ 520)), ((2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G031082P04AtanShifted : QI := ⟨((10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P04AtanPositive : QI := ⟨((12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082P04AtanValue : QI := ⟨((473924076879 : Rat) / 549755813888), ((29620254805 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_79719480d20cdf10 : q11EdgeS004G031082P04AtanSeries.lo = N3.frac (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_328d7e8eaddaa56d : q11EdgeS004G031082P04AtanSeries.hi = N3.frac (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanSeries_exact : atser q11EdgeS004G031082P04AtanRatio = q11EdgeS004G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P04AtanRatio q11EdgeS004G031082P04AtanDown q11EdgeS004G031082P04AtanUp q11EdgeS004G031082P04AtanH0 q11EdgeS004G031082P04AtanP6 q11EdgeS004G031082P04AtanSeries
    q11EdgeS004G031082P04AtanDown_exact q11EdgeS004G031082P04AtanUp_exact q11EdgeS004G031082P04AtanH0_exact q11EdgeS004G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04AtanDown = N3.frac (71825628605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P04AtanUp = N3.frac (35912814303) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082P04AtanH0 = N3.frac (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b50cd6dedb364418
  have hBridge7 : q11EdgeS004G031082P04AtanP6 = N3.frac (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64fec873934fe9c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71825628605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71825628605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (71825628605 : Int) * (1786960184519822020726686761481912067285790257359256192799311138437081893184296262160044294390742944644326443032996484898793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (128349538545243006721415615542370035570136941419013303363049597129221584219825544144197056559258787492047464917668695284611197030773765 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) = N3.frac (128349538545243006721415615542370035570136941419013303363049597129221584219825544144197056559258787492047464917668695284611197030773765) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71825628605 : Int) * (18851817489994006745009642893009829263601428321135108010990723039192241815365810317373544090098162836250831208972645967539306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) = N3.frac (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat)) = N3.frac (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((128349538545243006721415615542370035570136941419013303363049597129221584219825544144197056559258787492047464917668695284611197030773765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) - ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat))) = N3.frac (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((128349538545243006721415615542370035570136941419013303363049597129221584219825544144197056559258787492047464917668695284611197030773765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1354043641565552832142927547577001747301896835341378940023979931113438819827815674070549356867983301869365633038212412868629124508741455078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2017145924078576376613228066662860887211861669793918384365829613386665268342208093870739060787131066975393143050998710511936462615975650237641509241737824684945 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) + ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat))) = N3.frac (2017145924078576376613228066662860887211861669793918384365829613386665268342208093870739060787131066975393143050998710511936462615975650237641509241737824684945) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35912814303 : Int) * 1099511627776 - (71825628605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G031082P04AtanUp - q11EdgeS004G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2017145924078576376613228066662860887211861669793918384365829613386665268342208093870739060787131066975393143050998710511936462615975650237641509241737824684945 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) + ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P04AtanUp - q11EdgeS004G031082P04AtanDown)) = N3.frac (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P04AtanSeries.lo = N3.frac (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79719480d20cdf10
  have hBridge52 : q11EdgeS004G031082P04AtanSeries.hi = N3.frac (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328d7e8eaddaa56d
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) - ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat))) = q11EdgeS004G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanH0) + ((q11EdgeS004G031082P04AtanDown * q11EdgeS004G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P04AtanUp - q11EdgeS004G031082P04AtanDown)) = q11EdgeS004G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_15df6d30d4276ab7 : q11EdgeS004G031082P04AtanShifted.lo = N3.frac (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95a5fd6f88068cff : q11EdgeS004G031082P04AtanShifted.hi = N3.frac (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanShifted_exact : atanS q11EdgeS004G031082P04AtanReduced = q11EdgeS004G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P04AtanReduced q11EdgeS004G031082P04AtanRatio q11EdgeS004G031082P04AtanIndex q11EdgeS004G031082P04AtanSeries q11EdgeS004G031082P04AtanShifted
    q11EdgeS004G031082P04AtanIndex_exact q11EdgeS004G031082P04AtanRatio_exact q11EdgeS004G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P04AtanSeries.lo = N3.frac (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79719480d20cdf10
  have hBridge9 : q11EdgeS004G031082P04AtanSeries.hi = N3.frac (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_328d7e8eaddaa56d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2017145924078574499908740856806635537114280728069496623936815830235454395106023570644534779434606805193984524026142319571169071653571414317674940126081086403695 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P04AtanSeries.lo) = N3.frac (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2017145924106700209303024840675377696655068305042407505033098338484755413391473067865766329258794904657892142219177591334409214881640741050536217404062192880529 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P04AtanSeries.hi) = N3.frac (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P04AtanShifted.lo = N3.frac (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15df6d30d4276ab7
  have hBridge21 : q11EdgeS004G031082P04AtanShifted.hi = N3.frac (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95a5fd6f88068cff
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P04AtanSeries.lo) = q11EdgeS004G031082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P04AtanSeries.hi) = q11EdgeS004G031082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9c0bc03ac1a8f791 : q11EdgeS004G031082P04AtanPositive.lo = N3.frac (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c9e5e7313660f28 : q11EdgeS004G031082P04AtanPositive.hi = N3.frac (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P04AtanPositive_exact : atanP q11EdgeS004G031082P04AtanMagnitude = q11EdgeS004G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P04AtanMagnitude q11EdgeS004G031082P04AtanReduced q11EdgeS004G031082P04AtanShifted q11EdgeS004G031082P04AtanPositive
    q11EdgeS004G031082P04AtanReduced_exact q11EdgeS004G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04AtanMagnitude = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (7033611798262601287051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003493835612601287050 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P04AtanShifted.lo = N3.frac (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15df6d30d4276ab7
  have hBridge24 : q11EdgeS004G031082P04AtanShifted.hi = N3.frac (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95a5fd6f88068cff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10450266252943788755097883580241192029194692445702117118570012294315927888218782776801098508262838075234260611288205883967408853727320645055128375537534625206757489079479951301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P04AtanShifted.hi) = N3.frac (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10450266252930377371743121281214321067527668048270565654087002631898136265340676250486776594975769307137959681220001579364721316313374373035794777747328750716549941076074700859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P04AtanShifted.lo) = N3.frac (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P04AtanPositive.lo = N3.frac (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c0bc03ac1a8f791
  have hBridge46 : q11EdgeS004G031082P04AtanPositive.hi = N3.frac (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c9e5e7313660f28
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P04AtanShifted.hi) = q11EdgeS004G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P04AtanShifted.lo) = q11EdgeS004G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P04AtanValue_exact : atanI q11EdgeS004G031082P04AtanArgument = q11EdgeS004G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P04AtanArgument q11EdgeS004G031082P04AtanMagnitude q11EdgeS004G031082P04AtanPositive q11EdgeS004G031082P04AtanValue
    q11EdgeS004G031082P04AtanMagnitude_exact q11EdgeS004G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04AtanArgument = N3.frac (7033611798262601287051) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (7033611798262601287051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7033611798262601287051 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P04AtanPositive.lo = N3.frac (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c0bc03ac1a8f791
  have hBridge10 : q11EdgeS004G031082P04AtanPositive.hi = N3.frac (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c9e5e7313660f28
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (947848153758 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4223774421010582922115459454613664193230521292532546061816850744072370129519224218253270476483324198652621830495271017090167142445502158128401305632141291343018649228970819584 rfl
  have hInt13 : (12711106725516708174875085047624206427734740368229809439317770032356689265965918875807507439437049276252416214709647210442820361732411450351975396441080318936727430652666060859 : Int) * 1099511627776 < ((947848153758 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10521213572257588131358953534746256187929342803868439282410635223516664556385632314218419654398711077233547238157323322770851989665438594880317046894202900656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P04AtanPositive.lo) = N3.frac (947848153758) 1099511627776 := root129_rdn_cert (947848153758 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((947848153760 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4224758451926487703311310717150520365827382584076367615675617725576378131523521914252152774224656348620415881001054851340894570448894591983316855788007803177612876039151681535 rfl
  have hInt17 : (12711106725530119558303572286617418244669136830608160505706579015256485815565162831959774526153642327011075595432261691424938744489620694070614089891840897191978570418703032261 : Int) * 1099511627776 ≤ (947848153760 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10520229541341683350163102272209400015332481512324617728551868242012656554381334618219537356657378927265753187651539488520124561662046161025401496738336388822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G031082P04AtanPositive.hi) = N3.frac (947848153760) 1099511627776 := root129_rup_cert (947848153760 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P04AtanValue.lo = N3.frac (473924076879) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P04AtanValue.hi = N3.frac (29620254805) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (947848153758 : Int) * 549755813888 = (473924076879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P04AtanPositive.lo) = q11EdgeS004G031082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (947848153760 : Int) * 34359738368 = (29620254805 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P04AtanPositive.hi) = q11EdgeS004G031082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P04 : EV := ⟨⟨((134463204279 : Rat) / 1099511627776), ((134463204283 : Rat) / 1099511627776)⟩, ⟨((408991864669 : Rat) / 1099511627776), ((204495932335 : Rat) / 549755813888)⟩, ⟨((473924076879 : Rat) / 549755813888), ((29620254805 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G031082P04AtU_exact : edge q11EdgeS004G031082P04U q11EdgeS004G031082Y = q11EdgeS004G031082P04 := by
  refine q11Edge082_exact q11EdgeS004G031082P04U q11EdgeS004G031082Y q11EdgeS004G031082P04LogArgument q11EdgeS004G031082P04AtanArgument q11EdgeS004G031082P04LogValue q11EdgeS004G031082P04AtanValue q11EdgeS004G031082P04
    q11EdgeS004G031082P04LogArgument_exact q11EdgeS004G031082P04AtanArgument_exact q11EdgeS004G031082P04LogValue_exact q11EdgeS004G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P04U = N3.frac (7033611798262601287051) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (7033611798262601287051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7033611798262601287051 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P04LogValue.lo = N3.frac (408991864669) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G031082P04LogValue.hi = N3.frac (204495932335) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (408991864669 : Int) * (1099511627776 : Int) = (408991864669 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) = N3.frac (408991864669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (204495932335 : Int) * (549755813888 : Int) = (204495932335 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) = N3.frac (204495932335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P04AtanValue.lo = N3.frac (473924076879) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P04AtanValue.hi = N3.frac (29620254805) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((408991864669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-690519763107 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-690519763107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7033611798262601287051 : Int) * (-690519763107 : Int) * (7022349678303062352999869317120000 : Int) = (-4856847952722891714912049826627457 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4856847952722891714912049826627457) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (473924076879 : Int) * (5486210686174267463281147904 : Int) = (4465340763938089766514609375 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.lo) = N3.frac (4465340763938089766514609375) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4856847952722891714912049826627457 : Int) * 5486210686174267463281147904 + (4465340763938089766514609375 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (858788225117863186226650173372543 : Int) * 7022349678303062352999869317120000 * 5486210686174267463281147904 := rfl
  have hBridge57 : ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.lo)) = N3.frac (858788225117863186226650173372543) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((204495932335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-345259881553 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-345259881553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7033611798262601287051 : Int) * (-345259881553 : Int) * (3511174839151531176499934658560000 : Int) = (-2428423976357929051556893612670203 : Int) * 6386789826413462245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2428423976357929051556893612670203) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (342888167885891716455071744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (29620254805 : Int) * (342888167885891716455071744 : Int) = (279083797746719489114453125 : Int) * 1277357965282692449 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.hi) = N3.frac (279083797746719489114453125) (342888167885891716455071744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (342888167885891716455071744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2428423976357929051556893612670203 : Int) * 342888167885891716455071744 + (279083797746719489114453125 : Int) * 3511174839151531176499934658560000) * (3511174839151531176499934658560000 : Int) = (429394112568478516975106387329797 : Int) * 3511174839151531176499934658560000 * 342888167885891716455071744 := rfl
  have hBridge77 : ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.hi)) = N3.frac (429394112568478516975106387329797) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (134463204279 : Int) * 7022349678303062352999869317120000 ≤ (858788225117863186226650173372543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1969074100234118948346573638074368 rfl
  have hInt80 : (858788225117863186226650173372543 : Int) * 1099511627776 < ((134463204279 : Int)+1) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053275578068943404653295679045631 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.lo))) = N3.frac (134463204279) 1099511627776 := root129_rdn_cert (134463204279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3511174839151531176499934658560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((134463204283 : Int)-1) * 3511174839151531176499934658560000 < (429394112568478516975106387329797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947966328183159850154641663721471 rfl
  have hInt84 : (429394112568478516975106387329797 : Int) * 1099511627776 ≤ (134463204283 : Int) * 3511174839151531176499934658560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2563208510968371326345292994838528 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.hi))) = N3.frac (134463204283) 1099511627776 := root129_rup_cert (134463204283 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P04.g.lo = N3.frac (134463204279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (134463204279 : Int) * 1099511627776 = (134463204279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.lo))) = q11EdgeS004G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P04.g.hi = N3.frac (134463204283) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (134463204283 : Int) * 1099511627776 = (134463204283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P04AtanValue.hi))) = q11EdgeS004G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P04.l.lo = N3.frac (408991864669) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (408991864669 : Int) * 1099511627776 = (408991864669 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.lo) = q11EdgeS004G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P04.l.hi = N3.frac (204495932335) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (204495932335 : Int) * 549755813888 = (204495932335 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P04LogValue.hi) = q11EdgeS004G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P04.a.lo = N3.frac (473924076879) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (473924076879 : Int) * 549755813888 = (473924076879 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P04AtanValue.lo = q11EdgeS004G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P04.a.hi = N3.frac (29620254805) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (29620254805 : Int) * 34359738368 = (29620254805 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G031082P04AtanValue.hi = q11EdgeS004G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P04_exact : edge (q11EdgeS004G031082X - pinnedEdge 4) q11EdgeS004G031082Y = q11EdgeS004G031082P04 := by
  rw [q11EdgeS004G031082P04U_exact]
  exact q11EdgeS004G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
