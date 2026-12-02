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
def q11EdgeS004G031082P08U : Rat := ((3840216885055870164551 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082P08LogArgument : Rat := ((51109588367742397118578578762556955817031601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082P08AtanArgument : Rat := ((3840216885055870164551 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082P08U_exact : q11EdgeS004G031082X - pinnedEdge 8 = q11EdgeS004G031082P08U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (40 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (3840216885055870164551 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 8) = N3.frac (3840216885055870164551) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P08U = N3.frac (3840216885055870164551) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3840216885055870164551 : Int) * 6386789826413462245000 = (3840216885055870164551 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 8) = q11EdgeS004G031082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P08LogArgument_exact : q11EdgeS004G031082P08U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P08LogArgument := by
  have hBridge1 : q11EdgeS004G031082P08U = N3.frac (3840216885055870164551) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3840216885055870164551 : Int) * (3840216885055870164551 : Int) * (40791084286778503195773189768040440025000000 : Int) = (14747265724268210323556078762556955817031601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082P08U * q11EdgeS004G031082P08U) = N3.frac (14747265724268210323556078762556955817031601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08U ^ 2) = (q11EdgeS004G031082P08U * q11EdgeS004G031082P08U) := pow_two q11EdgeS004G031082P08U
  have hBridge8 : (q11EdgeS004G031082P08U ^ 2) = N3.frac (14747265724268210323556078762556955817031601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14747265724268210323556078762556955817031601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P08U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P08LogArgument = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 = (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P08U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P08AtanArgument_exact : q11EdgeS004G031082P08U / q11EdgeS004G031082Y = q11EdgeS004G031082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P08U = N3.frac (3840216885055870164551) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3840216885055870164551 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (3840216885055870164551 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P08U / q11EdgeS004G031082Y) = N3.frac (3840216885055870164551) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P08AtanArgument = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3840216885055870164551 : Int) * 6030117962650000000000 = (3840216885055870164551 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P08U / q11EdgeS004G031082Y) = q11EdgeS004G031082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P08LogK : Int := 0
def q11EdgeS004G031082P08LogDown : Rat := ((1377643857321 : Rat) / 1099511627776)
def q11EdgeS004G031082P08LogUp : Rat := ((688821928661 : Rat) / 549755813888)
def q11EdgeS004G031082P08LogY : Rat := ((278132229545 : Rat) / 2477155485097)
theorem q11EdgeS004G031082P08LogK_exact : logRed q11EdgeS004G031082P08LogArgument = q11EdgeS004G031082P08LogK := by
  have hBridge1 : q11EdgeS004G031082P08LogArgument = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (361441761816278082791907391953384585528401 : Int) * 51109588367742397118578578762556955817031601 + (-452871993680472230819686510316403910324236 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P08LogArgument.num = (51109588367742397118578578762556955817031601 : Int) ∧ q11EdgeS004G031082P08LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (361441761816278082791907391953384585528401) (-452871993680472230819686510316403910324236) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 51109588367742397118578578762556955817031601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51109588367742397118578578762556955817031601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51109588367742397118578578762556955817031601 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (51109588367742397118578578762556955817031601 : Int) * 1 * (81582168573557006391546379536080880050000000 : Int) = (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P08LogArgument / pow2z (1 : Int)) = N3.frac (51109588367742397118578578762556955817031601) (81582168573557006391546379536080880050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (51109588367742397118578578762556955817031601 : Int) * 3 ≤ (4 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172999909191000834210449781856652652748905197 rfl
  have hBridge42 : (q11EdgeS004G031082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (81582168573557006391546379536080880050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81582168573557006391546379536080880049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (51109588367742397118578578762556955817031601 : Int) * 3 < (2 : Int) * 81582168573557006391546379536080880050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9835572043886821427357022784490892648905196 rfl
  have hBridge46 : (q11EdgeS004G031082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51109588367742397118578578762556955817031601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G031082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G031082P08LogDown_exact : rdn (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK) = q11EdgeS004G031082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogArgument = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51109588367742397118578578762556955817031601 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK) = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1377643857321 : Int) * 40791084286778503195773189768040440025000000 ≤ (51109588367742397118578578762556955817031601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34188642728842451504261246736569966916349376 rfl
  have hInt18 : (51109588367742397118578578762556955817031601 : Int) * 1099511627776 < ((1377643857321 : Int)+1) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6602441557936051691511943031470473108650623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK)) = N3.frac (1377643857321) 1099511627776 := root129_rdn_cert (1377643857321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P08LogDown = N3.frac (1377643857321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377643857321 : Int) * 1099511627776 = (1377643857321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK)) = q11EdgeS004G031082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P08LogUp_exact : rup (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK) = q11EdgeS004G031082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G031082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogArgument = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51109588367742397118578578762556955817031601 : Int) * 1 * (40791084286778503195773189768040440025000000 : Int) = (51109588367742397118578578762556955817031601 : Int) * 40791084286778503195773189768040440025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK) = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40791084286778503195773189768040440025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1377643857322 : Int)-1) * 40791084286778503195773189768040440025000000 < (51109588367742397118578578762556955817031601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34188642728842451504261246736569966916349375 rfl
  have hInt18 : (51109588367742397118578578762556955817031601 : Int) * 1099511627776 ≤ (1377643857322 : Int) * 40791084286778503195773189768040440025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6602441557936051691511943031470473108650624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK)) = N3.frac (1377643857322) 1099511627776 := root129_rup_cert (1377643857322 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P08LogUp = N3.frac (688821928661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377643857322 : Int) * 549755813888 = (688821928661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P08LogArgument / pow2z q11EdgeS004G031082P08LogK)) = q11EdgeS004G031082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P08LogY_exact : logCoordinate q11EdgeS004G031082P08LogDown = q11EdgeS004G031082P08LogY := by
  have hBridge1 : q11EdgeS004G031082P08LogDown = N3.frac (1377643857321) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1377643857321 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (278132229545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P08LogDown - (1 : Rat)) = N3.frac (278132229545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1377643857321 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2477155485097 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P08LogDown + (1 : Rat)) = N3.frac (2477155485097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278132229545 : Int) * 1099511627776 * (2477155485097 : Int) = (278132229545 : Int) * 1099511627776 * (2477155485097 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P08LogDown - (1 : Rat)) / (q11EdgeS004G031082P08LogDown + (1 : Rat))) = N3.frac (278132229545) (2477155485097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P08LogDown = ((q11EdgeS004G031082P08LogDown - (1 : Rat)) / (q11EdgeS004G031082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P08LogDown = N3.frac (278132229545) (2477155485097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt23 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278132229545 : Int) * 2477155485097 = (278132229545 : Int) * 2477155485097 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P08LogDown = q11EdgeS004G031082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P08LogH0 : Rat := ((6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732 : Rat) / 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957)
def q11EdgeS004G031082P08LogH1 : Rat := ((330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151 : Rat) / 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973)
def q11EdgeS004G031082P08LogH2 : Rat := ((161578811110874843914785226686258378904119091395426298548297690940789514680672 : Rat) / 800613375358096045537737394205614291119732511293172749243844636431009391628985)
def q11EdgeS004G031082P08LogH3 : Rat := ((3764690794520956138422346749377952501872014226381519 : Rat) / 26094339163161350793204267843972255321934330315451733)
def q11EdgeS004G031082P08LogH4 : Rat := ((68195510104812740418256724 : Rat) / 607493630437269185520841491)
def q11EdgeS004G031082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P08LogP1 : Rat := ((77357537111672570907025 : Rat) / 6136299297346153389099409)
def q11EdgeS004G031082P08LogP2 : Rat := ((5984188547983799084121383087834526431194350625 : Rat) / 37654169066610895805489563988415952845504084149281)
def q11EdgeS004G031082P08LogP3 : Rat := ((462922087683902732996213784530820033926809729211923265028912125640625 : Rat) / 231057251185597704339895351863092147509302312061521716953490515564504874929)
def q11EdgeS004G031082P08LogP4 : Rat := ((35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625 : Rat) / 1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961)
def q11EdgeS004G031082P08LogP5 : Rat := ((2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625 : Rat) / 8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049)
def q11EdgeS004G031082P08LogP6 : Rat := ((214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625 : Rat) / 53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041)
theorem q11EdgeS004G031082P08LogH6_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 6 0 = q11EdgeS004G031082P08LogH6 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P08LogH5_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 5 1 = q11EdgeS004G031082P08LogH5 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6136299297346153389099409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH6)) = q11EdgeS004G031082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 5 0 q11EdgeS004G031082P08LogH6 q11EdgeS004G031082P08LogH5 q11EdgeS004G031082P08LogH6_exact hBridge32
theorem q11EdgeS004G031082P08LogH4_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 4 2 = q11EdgeS004G031082P08LogH4 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH4 = N3.frac (68195510104812740418256724) (607493630437269185520841491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67499292270807687280093499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (1 : Int) * (67499292270807687280093499 : Int) = (77357537111672570907025 : Int) * 6136299297346153389099409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH5) = N3.frac (77357537111672570907025) (67499292270807687280093499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67499292270807687280093499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (607493630437269185520841491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67499292270807687280093499 + (77357537111672570907025 : Int) * 9) * (607493630437269185520841491 : Int) = (68195510104812740418256724 : Int) * 9 * 67499292270807687280093499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH5)) = N3.frac (68195510104812740418256724) (607493630437269185520841491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607493630437269185520841491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607493630437269185520841491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68195510104812740418256724 : Int) * 607493630437269185520841491 = (68195510104812740418256724 : Int) * 607493630437269185520841491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH5)) = q11EdgeS004G031082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 4 1 q11EdgeS004G031082P08LogH5 q11EdgeS004G031082P08LogH4 q11EdgeS004G031082P08LogH5_exact hBridge32
theorem q11EdgeS004G031082P08LogH3_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 3 3 = q11EdgeS004G031082P08LogH3 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH3 = N3.frac (3764690794520956138422346749377952501872014226381519) (26094339163161350793204267843972255321934330315451733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH4 = N3.frac (68195510104812740418256724) (607493630437269185520841491) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (607493630437269185520841491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3727762737594478684743466834853179331704904330778819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (68195510104812740418256724 : Int) * (3727762737594478684743466834853179331704904330778819 : Int) = (5275436703782493382697130646396167166729985086100 : Int) * 6136299297346153389099409 * 607493630437269185520841491 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH4) = N3.frac (5275436703782493382697130646396167166729985086100) (3727762737594478684743466834853179331704904330778819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3727762737594478684743466834853179331704904330778819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26094339163161350793204267843972255321934330315451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3727762737594478684743466834853179331704904330778819 + (5275436703782493382697130646396167166729985086100 : Int) * 7) * (26094339163161350793204267843972255321934330315451733 : Int) = (3764690794520956138422346749377952501872014226381519 : Int) * 7 * 3727762737594478684743466834853179331704904330778819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH4)) = N3.frac (3764690794520956138422346749377952501872014226381519) (26094339163161350793204267843972255321934330315451733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26094339163161350793204267843972255321934330315451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26094339163161350793204267843972255321934330315451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3764690794520956138422346749377952501872014226381519 : Int) * 26094339163161350793204267843972255321934330315451733 = (3764690794520956138422346749377952501872014226381519 : Int) * 26094339163161350793204267843972255321934330315451733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH4)) = q11EdgeS004G031082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 3 2 q11EdgeS004G031082P08LogH4 q11EdgeS004G031082P08LogH3 q11EdgeS004G031082P08LogH4_exact hBridge32
theorem q11EdgeS004G031082P08LogH2_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 2 4 = q11EdgeS004G031082P08LogH2 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH2 = N3.frac (161578811110874843914785226686258378904119091395426298548297690940789514680672) (800613375358096045537737394205614291119732511293172749243844636431009391628985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH3 = N3.frac (3764690794520956138422346749377952501872014226381519) (26094339163161350793204267843972255321934330315451733) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26094339163161350793204267843972255321934330315451733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160122675071619209107547478841122858223946502258634549848768927286201878325797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (3764690794520956138422346749377952501872014226381519 : Int) * (160122675071619209107547478841122858223946502258634549848768927286201878325797 : Int) = (291227207851126961447549569027104136034517827358349739905752730917527270975 : Int) * 6136299297346153389099409 * 26094339163161350793204267843972255321934330315451733 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH3) = N3.frac (291227207851126961447549569027104136034517827358349739905752730917527270975) (160122675071619209107547478841122858223946502258634549848768927286201878325797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160122675071619209107547478841122858223946502258634549848768927286201878325797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (800613375358096045537737394205614291119732511293172749243844636431009391628985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160122675071619209107547478841122858223946502258634549848768927286201878325797 + (291227207851126961447549569027104136034517827358349739905752730917527270975 : Int) * 5) * (800613375358096045537737394205614291119732511293172749243844636431009391628985 : Int) = (161578811110874843914785226686258378904119091395426298548297690940789514680672 : Int) * 5 * 160122675071619209107547478841122858223946502258634549848768927286201878325797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH3)) = N3.frac (161578811110874843914785226686258378904119091395426298548297690940789514680672) (800613375358096045537737394205614291119732511293172749243844636431009391628985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (800613375358096045537737394205614291119732511293172749243844636431009391628985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800613375358096045537737394205614291119732511293172749243844636431009391628985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161578811110874843914785226686258378904119091395426298548297690940789514680672 : Int) * 800613375358096045537737394205614291119732511293172749243844636431009391628985 = (161578811110874843914785226686258378904119091395426298548297690940789514680672 : Int) * 800613375358096045537737394205614291119732511293172749243844636431009391628985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH3)) = q11EdgeS004G031082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 2 3 q11EdgeS004G031082P08LogH3 q11EdgeS004G031082P08LogH2 q11EdgeS004G031082P08LogH3_exact hBridge32
theorem q11EdgeS004G031082P08LogH1_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 1 5 = q11EdgeS004G031082P08LogH1 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH1 = N3.frac (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151) (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH2 = N3.frac (161578811110874843914785226686258378904119091395426298548297690940789514680672) (800613375358096045537737394205614291119732511293172749243844636431009391628985) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (800613375358096045537737394205614291119732511293172749243844636431009391628985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (161578811110874843914785226686258378904119091395426298548297690940789514680672 : Int) * (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) = (2499867775393886616271838587317960500306107831277668033684748958275780080863104696775396224055304160 : Int) * 6136299297346153389099409 * 800613375358096045537737394205614291119732511293172749243844636431009391628985 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH2) = N3.frac (2499867775393886616271838587317960500306107831277668033684748958275780080863104696775396224055304160) (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 + (2499867775393886616271838587317960500306107831277668033684748958275780080863104696775396224055304160 : Int) * 3) * (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) = (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151 : Int) * 3 * 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH2)) = N3.frac (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151) (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151 : Int) * 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 = (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151 : Int) * 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH2)) = q11EdgeS004G031082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 1 4 q11EdgeS004G031082P08LogH2 q11EdgeS004G031082P08LogH1 q11EdgeS004G031082P08LogH2_exact hBridge32
theorem q11EdgeS004G031082P08LogH0_exact : hsum (q11EdgeS004G031082P08LogY ^ 2) 0 6 = q11EdgeS004G031082P08LogH0 := by
  have hBridge1 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt2 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge6 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge8 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P08LogH0 = N3.frac (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732) (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P08LogH1 = N3.frac (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151) (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973) := rfl
  have hInt19 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77357537111672570907025 : Int) * (330020087285781681331619849841710090116194857044267963147557757827420482545728868522756502956896022151 : Int) * (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) = (25529541149807277585697026287673672844087231213895842391659483134701932907028312188655019971646742579961197197857712561510775 : Int) * 6136299297346153389099409 * 982560658531163384146044033763176388847666247638970885341619026607434107394597291477943320198522153973 := rfl
  have hBridge23 : ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH1) = N3.frac (25529541149807277585697026287673672844087231213895842391659483134701932907028312188655019971646742579961197197857712561510775) (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 + (25529541149807277585697026287673672844087231213895842391659483134701932907028312188655019971646742579961197197857712561510775 : Int) * 1) * (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) = (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732 : Int) * 1 * 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH1)) = N3.frac (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732) (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732 : Int) * 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 = (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732 : Int) * 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P08LogY ^ 2) * q11EdgeS004G031082P08LogH1)) = q11EdgeS004G031082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 0 5 q11EdgeS004G031082P08LogH1 q11EdgeS004G031082P08LogH0 q11EdgeS004G031082P08LogH1_exact hBridge32
theorem q11EdgeS004G031082P08LogP0_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P08LogP0 := by
  have hBridge1 : q11EdgeS004G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P08LogP1_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P08LogP1 := by
  have hBridge1 : q11EdgeS004G031082P08LogP1 = N3.frac (77357537111672570907025) (6136299297346153389099409) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77357537111672570907025 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 1 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP0 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77357537111672570907025 : Int) * 6136299297346153389099409 = (77357537111672570907025 : Int) * 6136299297346153389099409 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP0 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 0 q11EdgeS004G031082P08LogP0 q11EdgeS004G031082P08LogP1 q11EdgeS004G031082P08LogP0_exact hBridge19
theorem q11EdgeS004G031082P08LogP2_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P08LogP2 := by
  have hBridge1 : q11EdgeS004G031082P08LogP2 = N3.frac (5984188547983799084121383087834526431194350625) (37654169066610895805489563988415952845504084149281) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP1 = N3.frac (77357537111672570907025) (6136299297346153389099409) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37654169066610895805489563988415952845504084149281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77357537111672570907025 : Int) * (77357537111672570907025 : Int) * (37654169066610895805489563988415952845504084149281 : Int) = (5984188547983799084121383087834526431194350625 : Int) * 6136299297346153389099409 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP1 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (5984188547983799084121383087834526431194350625) (37654169066610895805489563988415952845504084149281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37654169066610895805489563988415952845504084149281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37654169066610895805489563988415952845504084149281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5984188547983799084121383087834526431194350625 : Int) * 37654169066610895805489563988415952845504084149281 = (5984188547983799084121383087834526431194350625 : Int) * 37654169066610895805489563988415952845504084149281 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP1 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 1 q11EdgeS004G031082P08LogP1 q11EdgeS004G031082P08LogP2 q11EdgeS004G031082P08LogP1_exact hBridge19
theorem q11EdgeS004G031082P08LogP3_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P08LogP3 := by
  have hBridge1 : q11EdgeS004G031082P08LogP3 = N3.frac (462922087683902732996213784530820033926809729211923265028912125640625) (231057251185597704339895351863092147509302312061521716953490515564504874929) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP2 = N3.frac (5984188547983799084121383087834526431194350625) (37654169066610895805489563988415952845504084149281) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (37654169066610895805489563988415952845504084149281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231057251185597704339895351863092147509302312061521716953490515564504874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5984188547983799084121383087834526431194350625 : Int) * (77357537111672570907025 : Int) * (231057251185597704339895351863092147509302312061521716953490515564504874929 : Int) = (462922087683902732996213784530820033926809729211923265028912125640625 : Int) * 37654169066610895805489563988415952845504084149281 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP2 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (462922087683902732996213784530820033926809729211923265028912125640625) (231057251185597704339895351863092147509302312061521716953490515564504874929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231057251185597704339895351863092147509302312061521716953490515564504874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231057251185597704339895351863092147509302312061521716953490515564504874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462922087683902732996213784530820033926809729211923265028912125640625 : Int) * 231057251185597704339895351863092147509302312061521716953490515564504874929 = (462922087683902732996213784530820033926809729211923265028912125640625 : Int) * 231057251185597704339895351863092147509302312061521716953490515564504874929 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP2 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 2 q11EdgeS004G031082P08LogP2 q11EdgeS004G031082P08LogP3 q11EdgeS004G031082P08LogP2_exact hBridge19
theorem q11EdgeS004G031082P08LogP4_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P08LogP4 := by
  have hBridge1 : q11EdgeS004G031082P08LogP4 = N3.frac (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625) (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP3 = N3.frac (462922087683902732996213784530820033926809729211923265028912125640625) (231057251185597704339895351863092147509302312061521716953490515564504874929) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (231057251185597704339895351863092147509302312061521716953490515564504874929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462922087683902732996213784530820033926809729211923265028912125640625 : Int) * (77357537111672570907025 : Int) * (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 : Int) = (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625 : Int) * 231057251185597704339895351863092147509302312061521716953490515564504874929 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP3 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625) (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625 : Int) * 1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 = (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625 : Int) * 1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP3 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 3 q11EdgeS004G031082P08LogP3 q11EdgeS004G031082P08LogP4 q11EdgeS004G031082P08LogP3_exact hBridge19
theorem q11EdgeS004G031082P08LogP5_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P08LogP5 := by
  have hBridge1 : q11EdgeS004G031082P08LogP5 = N3.frac (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625) (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP4 = N3.frac (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625) (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35810512577820449633464401101955808398708164229632410450199016116007737977925510915437890625 : Int) * (77357537111672570907025 : Int) * (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 : Int) = (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625 : Int) * 1417836448096916860239601780322043851151033546376581364129320384714912131882535774138446349492816961 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP4 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625) (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625 : Int) * 8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 = (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625 : Int) * 8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP4 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 4 q11EdgeS004G031082P08LogP4 q11EdgeS004G031082P08LogP5 q11EdgeS004G031082P08LogP4_exact hBridge19
theorem q11EdgeS004G031082P08LogP6_exact : (q11EdgeS004G031082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P08LogP6 := by
  have hBridge1 : q11EdgeS004G031082P08LogP6 = N3.frac (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625) (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041) := rfl
  have hBridge2 : q11EdgeS004G031082P08LogP5 = N3.frac (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625) (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049) := rfl
  have hBridge3 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hInt4 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge8 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge10 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge9.trans hBridge8
  have hInt11 : (8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2770213055726762816940923626449508223927263126408658180143851137208583112651442726388354107143279084547708994140625 : Int) * (77357537111672570907025 : Int) * (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 : Int) = (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625 : Int) * 8700268800208876809053131731242150033849727355316608992100065097053241722550157800835578523315061782176922252363562270276049 * 6136299297346153389099409 := rfl
  have hBridge15 : (q11EdgeS004G031082P08LogP5 * (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625) (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625 : Int) * 53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 = (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625 : Int) * 53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 := rfl
  have hBridge19 : (q11EdgeS004G031082P08LogP5 * (q11EdgeS004G031082P08LogY ^ 2)) = q11EdgeS004G031082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08LogY ^ 2) 5 q11EdgeS004G031082P08LogP5 q11EdgeS004G031082P08LogP6 q11EdgeS004G031082P08LogP5_exact hBridge19
def q11EdgeS004G031082P08LogPositive : QI := ⟨((247949309995 : Rat) / 1099511627776), ((123974654999 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P08LogPositive_exact : logPos q11EdgeS004G031082P08LogArgument q11EdgeS004G031082P08LogK = q11EdgeS004G031082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P08LogArgument q11EdgeS004G031082P08LogK q11EdgeS004G031082P08LogDown q11EdgeS004G031082P08LogUp q11EdgeS004G031082P08LogY q11EdgeS004G031082P08LogH0 q11EdgeS004G031082P08LogP6 q11EdgeS004G031082P08LogPositive
    q11EdgeS004G031082P08LogDown_exact q11EdgeS004G031082P08LogUp_exact q11EdgeS004G031082P08LogY_exact q11EdgeS004G031082P08LogH0_exact q11EdgeS004G031082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08LogDown = N3.frac (1377643857321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P08LogUp = N3.frac (688821928661) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082P08LogY = N3.frac (278132229545) (2477155485097) := rfl
  have hBridge7 : q11EdgeS004G031082P08LogH0 = N3.frac (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732) (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957) := rfl
  have hBridge8 : q11EdgeS004G031082P08LogP6 = N3.frac (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625) (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1377643857321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1377643857320 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2477155485097 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2477155485096 rfl
  have hInt15 : (0 : Int) * 2477155485097 ≤ (278132229545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278132229545 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (278132229545 : Int) * (6054815819694558906259517316038483646301948288448305873917004595392598446634287668167710936628984557628568318085806365862812732 : Int) * (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) = (1684039423415984389503296207485317843566982071743424081190656150404554040553298130390384567783699681482609244295556071156578082755972566940 : Int) * 2477155485097 * 6029286278544751628673820289750809973457861057234410031525345112257896513727259355979055916657337815048607120887948653301301957 := rfl
  have hBridge21 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0) = N3.frac (1684039423415984389503296207485317843566982071743424081190656150404554040553298130390384567783699681482609244295556071156578082755972566940) (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1684039423415984389503296207485317843566982071743424081190656150404554040553298130390384567783699681482609244295556071156578082755972566940 : Int) * (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) = (3368078846831968779006592414970635687133964143486848162381312300809108081106596260780769135567399362965218488591112142313156165511945133880 : Int) * 1 * 14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) = N3.frac (3368078846831968779006592414970635687133964143486848162381312300809108081106596260780769135567399362965218488591112142313156165511945133880) (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (132249022840484648053170362450759583678962261881184441384011594498295573841179663367918235970065071879780153718544982130382321312214327788281474344485750027123977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278132229545 : Int) * (214296859265622930394945044666041534639435353492351615490746196128105056888990828784969200428707336201367744409788844290309285566650390625 : Int) * (132249022840484648053170362450759583678962261881184441384011594498295573841179663367918235970065071879780153718544982130382321312214327788281474344485750027123977 : Int) = (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 2477155485097 * 53387453325444391747820487114566809854024678360205575704131326925970024497416871267436327056847522897928203322871332159460229478791350688605932755041 := rfl
  have hBridge31 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) = N3.frac (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625) (132249022840484648053170362450759583678962261881184441384011594498295573841179663367918235970065071879780153718544982130382321312214327788281474344485750027123977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2477155485097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (278132229545 : Int) * (278132229545 : Int) * (6136299297346153389099409 : Int) = (77357537111672570907025 : Int) * 2477155485097 * 2477155485097 := rfl
  have hBridge36 : (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) = N3.frac (77357537111672570907025) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082P08LogY ^ 2) = (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogY) := pow_two q11EdgeS004G031082P08LogY
  have hBridge38 : (q11EdgeS004G031082P08LogY ^ 2) = N3.frac (77357537111672570907025) (6136299297346153389099409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6136299297346153389099409 - (77357537111672570907025 : Int) * 1) * (6136299297346153389099409 : Int) = (6058941760234480818192384 : Int) * 1 * 6136299297346153389099409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2)) = N3.frac (6058941760234480818192384) (6136299297346153389099409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (132249022840484648053170362450759583678962261881184441384011594498295573841179663367918235970065071879780153718544982130382321312214327788281474344485750027123977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6136299297346153389099409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (130581819499084771000644567365956811103371897946673217825412353907135805243941075555502310292633019938814061029978262778886033268213369012564365416847461058609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6058941760234480818192384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 6136299297346153389099409 * (130581819499084771000644567365956811103371897946673217825412353907135805243941075555502310292633019938814061029978262778886033268213369012564365416847461058609152 : Int) = (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 132249022840484648053170362450759583678962261881184441384011594498295573841179663367918235970065071879780153718544982130382321312214327788281474344485750027123977 * (6058941760234480818192384 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))) = N3.frac (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625) (130581819499084771000644567365956811103371897946673217825412353907135805243941075555502310292633019938814061029978262778886033268213369012564365416847461058609152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (130581819499084771000644567365956811103371897946673217825412353907135805243941075555502310292633019938814061029978262778886033268213369012564365416847461058609152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * (65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 : Int) = (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 1 * 130581819499084771000644567365956811103371897946673217825412353907135805243941075555502310292633019938814061029978262778886033268213369012564365416847461058609152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2)))) = N3.frac (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625) (65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G031082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G031082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G031082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((688821928661 : Int) * 1099511627776 - (1377643857321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1377643857321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1377643857321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1377643857321 : Int) = (1 : Int) * 1099511627776 * (1377643857321 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) / q11EdgeS004G031082P08LogDown) = N3.frac (1) (1377643857321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3368078846831968779006592414970635687133964143486848162381312300809108081106596260780769135567399362965218488591112142313156165511945133880 : Int) * 65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 - (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829) * (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) = (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945 : Int) * 14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 * 65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) = N3.frac (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945) (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945 : Int) * 1 + (0 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) * (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) = (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogK : Rat) * L2.lo)) = N3.frac (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945) (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3368078846831968779006592414970635687133964143486848162381312300809108081106596260780769135567399362965218488591112142313156165511945133880 : Int) * 65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 + (59602863252038797004022412670715741978839502546722956921523798844837705908524080775020847099392341239984301831142281385132564832268561842076416015625 : Int) * 14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829) * (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) = (3401165596152536465058033516622209550153199409793107109390366374734126576541319377780135196976970611593026949857525510340079387831670612264934262503711646512337695 : Int) * 14935479576117210083950878114641868777049673501721530262883769334405547559430874269512630066599395657961334439177354967649814519794010434829 * 65290909749542385500322283682978405551685948973336608912706176953567902621970537777751155146316509969407030514989131389443016634106684506282182708423730529304576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) = N3.frac (3401165596152536465058033516622209550153199409793107109390366374734126576541319377780135196976970611593026949857525510340079387831670612264934262503711646512337695) (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1377643857321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3401165596152536465058033516622209550153199409793107109390366374734126576541319377780135196976970611593026949857525510340079387831670612264934262503711646512337695 : Int) * 1377643857321 + (1 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) * (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) = (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 * 1377643857321 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) / q11EdgeS004G031082P08LogDown)) = N3.frac (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231) (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231 : Int) * 1 + (0 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) * (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Int) = (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) / q11EdgeS004G031082P08LogDown)) + ((q11EdgeS004G031082P08LogK : Rat) * L2.hi)) = N3.frac (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231) (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (247949309995 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 ≤ (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467098786973370616787094725228814294714847060468473649478317051080419248798579702114016676860274046007704138139626982119844054056636278152863825803484878969241600 rfl
  have hInt114 : (3401165596124999942235591592406351195499328736998883259213780368636382581475004357650397071658910980233107688204652762894091653831739367312426186932672342313118945 : Int) * 1099511627776 < ((247949309995 : Int)+1) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14615101365170920433787352805539197387724607152372283009356809825193766256876614524546500161938839756925319910822862368841492788422007842798320379842396873300115455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogK : Rat) * L2.lo))) = N3.frac (247949309995) 1099511627776 := root129_rdn_cert (247949309995 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((247949309998 : Int)-1) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 < (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12616683439742250784405746426712534715072222004627695732017670476990234966536658135939718772177875150197728650660798916568342816068336566088787933327417517145063423 rfl
  have hInt118 : (3401165596163484287364934740724324611225902379845331427352157823852532562152494548232398146755785696136172030396714132582005402249563150520803057293987622081811231 : Int) * 1099511627776 ≤ (247949309998 : Int) * 15082200152144291050574447530768011682439454212840756658835126876274185505675194226660516838799113802933024048962489350961336842478644120951184205645881752269357056 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2465516712402040266168701104055476967367232208213060926817456399283950539138536090720798066621238652735295398301690434392994026410307554862396272318464235124293632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) / q11EdgeS004G031082P08LogDown)) + ((q11EdgeS004G031082P08LogK : Rat) * L2.hi))) = N3.frac (247949309998) 1099511627776 := root129_rup_cert (247949309998 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082P08LogPositive.lo = N3.frac (247949309995) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G031082P08LogPositive.hi = N3.frac (123974654999) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (247949309995 : Int) * 1099511627776 = (247949309995 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogK : Rat) * L2.lo))) = q11EdgeS004G031082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (247949309998 : Int) * 549755813888 = (123974654999 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082P08LogY * q11EdgeS004G031082P08LogP6) / ((1 : Rat) - (q11EdgeS004G031082P08LogY ^ 2))))) + ((q11EdgeS004G031082P08LogUp - q11EdgeS004G031082P08LogDown) / q11EdgeS004G031082P08LogDown)) + ((q11EdgeS004G031082P08LogK : Rat) * L2.hi))) = q11EdgeS004G031082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082P08LogValue : QI := ⟨((247949309995 : Rat) / 1099511627776), ((123974654999 : Rat) / 549755813888)⟩
theorem q11EdgeS004G031082P08LogValue_exact : logI q11EdgeS004G031082P08LogArgument = q11EdgeS004G031082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P08LogArgument q11EdgeS004G031082P08LogK q11EdgeS004G031082P08LogPositive q11EdgeS004G031082P08LogValue q11EdgeS004G031082P08LogK_exact q11EdgeS004G031082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08LogArgument = N3.frac (51109588367742397118578578762556955817031601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (51109588367742397118578578762556955817031601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51109588367742397118578578762556955817031600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P08LogPositive.lo = N3.frac (247949309995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082P08LogPositive.hi = N3.frac (123974654999) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G031082P08LogValue.lo = N3.frac (247949309995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082P08LogValue.hi = N3.frac (123974654999) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (247949309995 : Int) * 1099511627776 = (247949309995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082P08LogPositive.lo = q11EdgeS004G031082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123974654999 : Int) * 549755813888 = (123974654999 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G031082P08LogPositive.hi = q11EdgeS004G031082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P08AtanMagnitude : Rat := ((3840216885055870164551 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P08AtanReduced : Rat := ((3840216885055870164551 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082P08AtanRatio : Rat := ((-2729486347726519341796 : Rat) / 35641122505767610493653)
def q11EdgeS004G031082P08AtanDown : Rat := ((-328919343 : Rat) / 4294967296)
def q11EdgeS004G031082P08AtanUp : Rat := ((-84203351807 : Rat) / 1099511627776)
def q11EdgeS004G031082P08AtanIndex : Nat := 3
theorem q11EdgeS004G031082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P08AtanArgument = q11EdgeS004G031082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P08AtanArgument = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (3840216885055870164551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840216885055870164551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P08AtanMagnitude = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3840216885055870164551 : Int) * 6030117962650000000000 = (3840216885055870164551 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P08AtanArgument = q11EdgeS004G031082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P08AtanMagnitude = q11EdgeS004G031082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P08AtanMagnitude = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (3840216885055870164551 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2189901077594129835449 rfl
  have hBridge6 : q11EdgeS004G031082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P08AtanReduced = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3840216885055870164551 : Int) * 6030117962650000000000 = (3840216885055870164551 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P08AtanMagnitude = q11EdgeS004G031082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P08AtanIndex_exact : atIdx q11EdgeS004G031082P08AtanReduced = q11EdgeS004G031082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P08AtanReduced = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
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
  have hInt12 : (1 : Int) * 6030117962650000000000 ≤ (3840216885055870164551 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24691617117796961316408 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 6030117962650000000000 ≤ (3840216885055870164551 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12631381192496961316408 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 6030117962650000000000 ≤ (3840216885055870164551 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571145267196961316408 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P08AtanIndex]
theorem q11EdgeS004G031082P08AtanRatio_exact : (q11EdgeS004G031082P08AtanReduced - (q11EdgeS004G031082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P08AtanReduced * ((q11EdgeS004G031082P08AtanIndex : Rat) / 4)) = q11EdgeS004G031082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P08AtanReduced = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3840216885055870164551 : Int) * 4 - (3 : Int) * 6030117962650000000000) * (6030117962650000000000 : Int) = (-682371586931629835449 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P08AtanReduced - ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-682371586931629835449) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3840216885055870164551 : Int) * (3 : Int) * (24120471850600000000000 : Int) = (11520650655167610493653 : Int) * 6030117962650000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P08AtanReduced * ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (11520650655167610493653) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 24120471850600000000000 + (11520650655167610493653 : Int) * 1) * (24120471850600000000000 : Int) = (35641122505767610493653 : Int) * 1 * 24120471850600000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P08AtanReduced * ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35641122505767610493653) (24120471850600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24120471850600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35641122505767610493653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35641122505767610493653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-682371586931629835449 : Int) * 24120471850600000000000 * (35641122505767610493653 : Int) = (-2729486347726519341796 : Int) * 6030117962650000000000 * (35641122505767610493653 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P08AtanReduced - ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P08AtanReduced * ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2729486347726519341796) (35641122505767610493653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P08AtanRatio = N3.frac (-2729486347726519341796) (35641122505767610493653) := rfl
  have hInt35 : (35641122505767610493653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35641122505767610493653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2729486347726519341796 : Int) * 35641122505767610493653 = (-2729486347726519341796 : Int) * 35641122505767610493653 := rfl
  have hBridge38 : ((q11EdgeS004G031082P08AtanReduced - ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P08AtanReduced * ((q11EdgeS004G031082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P08AtanDown_exact : rdn q11EdgeS004G031082P08AtanRatio = q11EdgeS004G031082P08AtanDown := by
  have hBridge1 : q11EdgeS004G031082P08AtanRatio = N3.frac (-2729486347726519341796) (35641122505767610493653) := rfl
  have hInt2 : 0 < (35641122505767610493653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-84203351808 : Int) * 35641122505767610493653 ≤ (-2729486347726519341796 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4022177107708038748928 rfl
  have hInt4 : (-2729486347726519341796 : Int) * 1099511627776 < ((-84203351808 : Int)+1) * 35641122505767610493653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31618945398059571744724 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P08AtanRatio) = N3.frac (-84203351808) 1099511627776 := root129_rdn_cert (-84203351808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84203351808 : Int) * 4294967296 = (-328919343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P08AtanRatio) = q11EdgeS004G031082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P08AtanUp_exact : rup q11EdgeS004G031082P08AtanRatio = q11EdgeS004G031082P08AtanUp := by
  have hBridge1 : q11EdgeS004G031082P08AtanRatio = N3.frac (-2729486347726519341796) (35641122505767610493653) := rfl
  have hInt2 : 0 < (35641122505767610493653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-84203351807 : Int)-1) * 35641122505767610493653 < (-2729486347726519341796 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4022177107708038748927 rfl
  have hInt4 : (-2729486347726519341796 : Int) * 1099511627776 ≤ (-84203351807 : Int) * 35641122505767610493653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31618945398059571744725 rfl
  have hBridge5 : (rup q11EdgeS004G031082P08AtanRatio) = N3.frac (-84203351807) 1099511627776 := root129_rup_cert (-84203351807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P08AtanUp = N3.frac (-84203351807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-84203351807 : Int) * 1099511627776 = (-84203351807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P08AtanRatio) = q11EdgeS004G031082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P08AtanH0 : Rat := ((820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877 : Rat) / (385 * 2 ^ 320))
def q11EdgeS004G031082P08AtanH1 : Rat := ((44423734907360326035896141487163532460429636938950494514231599379452696120801001 : Rat) / (1155 * 2 ^ 256))
def q11EdgeS004G031082P08AtanH2 : Rat := ((481321231004879176703405270408224223980316252735017830593597 : Rat) / (385 * 2 ^ 192))
def q11EdgeS004G031082P08AtanH3 : Rat := ((3726113516831704409339651179482913667271 : Rat) / (77 * 2 ^ 128))
def q11EdgeS004G031082P08AtanH4 : Rat := ((201940493403009102935 : Rat) / (99 * 2 ^ 64))
def q11EdgeS004G031082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P08AtanP1 : Rat := ((108187934199551649 : Rat) / (1 * 2 ^ 64))
def q11EdgeS004G031082P08AtanP2 : Rat := ((11704629106366517303027192618619201 : Rat) / (1 * 2 ^ 128))
def q11EdgeS004G031082P08AtanP3 : Rat := ((1266299643589737792898598841434570267806823662612449 : Rat) / (1 * 2 ^ 192))
def q11EdgeS004G031082P08AtanP4 : Rat := ((136998342517602257421863736200135642049604985707577175316899845878401 : Rat) / (1 * 2 ^ 256))
def q11EdgeS004G031082P08AtanP5 : Rat := ((14821567665741992023861946043669082845148350314474717439659646739752081226414773033249 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082P08AtanP6 : Rat := ((1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS004G031082P08AtanH6_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 6 0 = q11EdgeS004G031082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P08AtanH5_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 5 1 = q11EdgeS004G031082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-108187934199551649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH6)) = q11EdgeS004G031082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 5 0 q11EdgeS004G031082P08AtanH6 q11EdgeS004G031082P08AtanH5 q11EdgeS004G031082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8d234ba4f1cdcce : q11EdgeS004G031082P08AtanH4 = N3.frac (201940493403009102935) (((99 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanH4_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 4 2 = q11EdgeS004G031082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH4 = N3.frac (201940493403009102935) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_c8d234ba4f1cdcce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108187934199551649 : Int) * (1 : Int) * (((11 * 2 ^ 64 : Nat) : Int) : Int) = (-108187934199551649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH5) = N3.frac (-108187934199551649) (((11 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 64 : Nat) : Int) + (-108187934199551649 : Int) * 9) * (((99 * 2 ^ 64 : Nat) : Int) : Int) = (201940493403009102935 : Int) * 9 * ((11 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH5)) = N3.frac (201940493403009102935) (((99 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (201940493403009102935 : Int) * ((99 * 2 ^ 64 : Nat) : Int) = (201940493403009102935 : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH5)) = q11EdgeS004G031082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 4 1 q11EdgeS004G031082P08AtanH5 q11EdgeS004G031082P08AtanH4 q11EdgeS004G031082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d99e75d689b29c2 : q11EdgeS004G031082P08AtanH3 = N3.frac (3726113516831704409339651179482913667271) (((77 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanH3_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 3 3 = q11EdgeS004G031082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH3 = N3.frac (3726113516831704409339651179482913667271) (((77 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_9d99e75d689b29c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH4 = N3.frac (201940493403009102935) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_c8d234ba4f1cdcce
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108187934199551649 : Int) * (201940493403009102935 : Int) * (((11 * 2 ^ 128 : Nat) : Int) : Int) = (-2427502756945526965352786038076665535 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH4) = N3.frac (-2427502756945526965352786038076665535) (((11 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 128 : Nat) : Int) + (-2427502756945526965352786038076665535 : Int) * 7) * (((77 * 2 ^ 128 : Nat) : Int) : Int) = (3726113516831704409339651179482913667271 : Int) * 7 * ((11 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH4)) = N3.frac (3726113516831704409339651179482913667271) (((77 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3726113516831704409339651179482913667271 : Int) * ((77 * 2 ^ 128 : Nat) : Int) = (3726113516831704409339651179482913667271 : Int) * ((77 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH4)) = q11EdgeS004G031082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 3 2 q11EdgeS004G031082P08AtanH4 q11EdgeS004G031082P08AtanH3 q11EdgeS004G031082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f42c88a1cfa7af89 : q11EdgeS004G031082P08AtanH2 = N3.frac (481321231004879176703405270408224223980316252735017830593597) (((385 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanH2_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 2 4 = q11EdgeS004G031082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH2 = N3.frac (481321231004879176703405270408224223980316252735017830593597) (((385 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_f42c88a1cfa7af89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH3 = N3.frac (3726113516831704409339651179482913667271) (((77 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_9d99e75d689b29c2
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108187934199551649 : Int) * (3726113516831704409339651179482913667271 : Int) * (((77 * 2 ^ 192 : Nat) : Int) : Int) = (-403120523979048422390103035753218011913023297742565379879 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((77 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH3) = N3.frac (-403120523979048422390103035753218011913023297742565379879) (((77 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 192 : Nat) : Int) + (-403120523979048422390103035753218011913023297742565379879 : Int) * 5) * (((385 * 2 ^ 192 : Nat) : Int) : Int) = (481321231004879176703405270408224223980316252735017830593597 : Int) * 5 * ((77 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH3)) = N3.frac (481321231004879176703405270408224223980316252735017830593597) (((385 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (481321231004879176703405270408224223980316252735017830593597 : Int) * ((385 * 2 ^ 192 : Nat) : Int) = (481321231004879176703405270408224223980316252735017830593597 : Int) * ((385 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH3)) = q11EdgeS004G031082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 2 3 q11EdgeS004G031082P08AtanH3 q11EdgeS004G031082P08AtanH2 q11EdgeS004G031082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_72c3b74ab9ae23cc : q11EdgeS004G031082P08AtanH1 = N3.frac (44423734907360326035896141487163532460429636938950494514231599379452696120801001) (((1155 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanH1_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 1 5 = q11EdgeS004G031082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH1 = N3.frac (44423734907360326035896141487163532460429636938950494514231599379452696120801001) (((1155 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_72c3b74ab9ae23cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH2 = N3.frac (481321231004879176703405270408224223980316252735017830593597) (((385 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_f42c88a1cfa7af89
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-108187934199551649 : Int) * (481321231004879176703405270408224223980316252735017830593597 : Int) * (((385 * 2 ^ 256 : Nat) : Int) : Int) = (-52073149668803067392895913727104021026435719107040880319856821197952930191453 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((385 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH2) = N3.frac (-52073149668803067392895913727104021026435719107040880319856821197952930191453) (((385 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 256 : Nat) : Int) + (-52073149668803067392895913727104021026435719107040880319856821197952930191453 : Int) * 3) * (((1155 * 2 ^ 256 : Nat) : Int) : Int) = (44423734907360326035896141487163532460429636938950494514231599379452696120801001 : Int) * 3 * ((385 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH2)) = N3.frac (44423734907360326035896141487163532460429636938950494514231599379452696120801001) (((1155 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (44423734907360326035896141487163532460429636938950494514231599379452696120801001 : Int) * ((1155 * 2 ^ 256 : Nat) : Int) = (44423734907360326035896141487163532460429636938950494514231599379452696120801001 : Int) * ((1155 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH2)) = q11EdgeS004G031082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 1 4 q11EdgeS004G031082P08AtanH2 q11EdgeS004G031082P08AtanH1 q11EdgeS004G031082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e4c1965db35e903 : q11EdgeS004G031082P08AtanH0 = N3.frac (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877) (((385 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanH0_exact : hsum (-q11EdgeS004G031082P08AtanDown ^ 2) 0 6 = q11EdgeS004G031082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge8 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (-108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P08AtanH0 = N3.frac (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877) (((385 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e4c1965db35e903
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P08AtanH1 = N3.frac (44423734907360326035896141487163532460429636938950494514231599379452696120801001) (((1155 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_72c3b74ab9ae23cc
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-108187934199551649 : Int) * (44423734907360326035896141487163532460429636938950494514231599379452696120801001 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1602037369685274874297542894569539441178871469312966476470644614686346289372145650574558983466883 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1155 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH1) = N3.frac (-1602037369685274874297542894569539441178871469312966476470644614686346289372145650574558983466883) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1602037369685274874297542894569539441178871469312966476470644614686346289372145650574558983466883 : Int) * 1) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877 : Int) * 1 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH1)) = N3.frac (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877 : Int) * ((385 * 2 ^ 320 : Nat) : Int) = (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877 : Int) * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P08AtanDown ^ 2)) * q11EdgeS004G031082P08AtanH1)) = q11EdgeS004G031082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P08AtanDown ^ 2) 0 5 q11EdgeS004G031082P08AtanH1 q11EdgeS004G031082P08AtanH0 q11EdgeS004G031082P08AtanH1_exact hBridge33
theorem q11EdgeS004G031082P08AtanP0_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c59d902b273d42ab : q11EdgeS004G031082P08AtanP1 = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP1_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP1 = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_c59d902b273d42ab
  have hBridge2 : q11EdgeS004G031082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP0 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108187934199551649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (108187934199551649 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP0 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 0 q11EdgeS004G031082P08AtanP0 q11EdgeS004G031082P08AtanP1 q11EdgeS004G031082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6fa2b04f906f7b0e : q11EdgeS004G031082P08AtanP2 = N3.frac (11704629106366517303027192618619201) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP2_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP2 = N3.frac (11704629106366517303027192618619201) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_6fa2b04f906f7b0e
  have hBridge2 : q11EdgeS004G031082P08AtanP1 = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_c59d902b273d42ab
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108187934199551649 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (11704629106366517303027192618619201 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP1 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (11704629106366517303027192618619201) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11704629106366517303027192618619201 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (11704629106366517303027192618619201 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP1 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 1 q11EdgeS004G031082P08AtanP1 q11EdgeS004G031082P08AtanP2 q11EdgeS004G031082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_100a1d49d57c83c3 : q11EdgeS004G031082P08AtanP3 = N3.frac (1266299643589737792898598841434570267806823662612449) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP3_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP3 = N3.frac (1266299643589737792898598841434570267806823662612449) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_100a1d49d57c83c3
  have hBridge2 : q11EdgeS004G031082P08AtanP2 = N3.frac (11704629106366517303027192618619201) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_6fa2b04f906f7b0e
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11704629106366517303027192618619201 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (1266299643589737792898598841434570267806823662612449 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP2 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (1266299643589737792898598841434570267806823662612449) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1266299643589737792898598841434570267806823662612449 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (1266299643589737792898598841434570267806823662612449 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP2 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 2 q11EdgeS004G031082P08AtanP2 q11EdgeS004G031082P08AtanP3 q11EdgeS004G031082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4dbef0dfcff10f65 : q11EdgeS004G031082P08AtanP4 = N3.frac (136998342517602257421863736200135642049604985707577175316899845878401) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP4_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP4 = N3.frac (136998342517602257421863736200135642049604985707577175316899845878401) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_4dbef0dfcff10f65
  have hBridge2 : q11EdgeS004G031082P08AtanP3 = N3.frac (1266299643589737792898598841434570267806823662612449) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_100a1d49d57c83c3
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1266299643589737792898598841434570267806823662612449 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (136998342517602257421863736200135642049604985707577175316899845878401 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP3 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (136998342517602257421863736200135642049604985707577175316899845878401) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136998342517602257421863736200135642049604985707577175316899845878401 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (136998342517602257421863736200135642049604985707577175316899845878401 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP3 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 3 q11EdgeS004G031082P08AtanP3 q11EdgeS004G031082P08AtanP4 q11EdgeS004G031082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66c2fa1fe1802990 : q11EdgeS004G031082P08AtanP5 = N3.frac (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP5_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP5 = N3.frac (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66c2fa1fe1802990
  have hBridge2 : q11EdgeS004G031082P08AtanP4 = N3.frac (136998342517602257421863736200135642049604985707577175316899845878401) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_4dbef0dfcff10f65
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136998342517602257421863736200135642049604985707577175316899845878401 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP4 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP4 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 4 q11EdgeS004G031082P08AtanP4 q11EdgeS004G031082P08AtanP5 q11EdgeS004G031082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc3428700c38281d : q11EdgeS004G031082P08AtanP6 = N3.frac (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanP6_exact : (q11EdgeS004G031082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P08AtanP6 = N3.frac (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_bc3428700c38281d
  have hBridge2 : q11EdgeS004G031082P08AtanP5 = N3.frac (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66c2fa1fe1802990
  have hBridge3 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-328919343 : Int) * (-328919343 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (108187934199551649 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P08AtanDown ^ 2) = (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanDown) := pow_two q11EdgeS004G031082P08AtanDown
  have hBridge10 : (q11EdgeS004G031082P08AtanDown ^ 2) = N3.frac (108187934199551649) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14821567665741992023861946043669082845148350314474717439659646739752081226414773033249 : Int) * (108187934199551649 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P08AtanP5 * (q11EdgeS004G031082P08AtanDown ^ 2)) = N3.frac (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P08AtanP5 * (q11EdgeS004G031082P08AtanDown ^ 2)) = q11EdgeS004G031082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P08AtanDown ^ 2) 5 q11EdgeS004G031082P08AtanP5 q11EdgeS004G031082P08AtanP6 q11EdgeS004G031082P08AtanP5_exact hBridge19
def q11EdgeS004G031082P08AtanSeries : QI := ⟨((-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543 : Rat) / (5005 * 2 ^ 416)), ((-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753 : Rat) / (5005 * 2 ^ 416))⟩
def q11EdgeS004G031082P08AtanShifted : QI := ⟨((45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Rat) / (477313995361328125 * 2 ^ 416)), ((45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Rat) / (477313995361328125 * 2 ^ 416))⟩
def q11EdgeS004G031082P08AtanPositive : QI := ⟨((45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Rat) / (477313995361328125 * 2 ^ 416)), ((45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Rat) / (477313995361328125 * 2 ^ 416))⟩
def q11EdgeS004G031082P08AtanValue : QI := ⟨((311748818561 : Rat) / 549755813888), ((155874409281 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a37549cdf1dbcaac : q11EdgeS004G031082P08AtanSeries.lo = N3.frac (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543) (((5005 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51fee799e34f8bee : q11EdgeS004G031082P08AtanSeries.hi = N3.frac (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753) (((5005 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanSeries_exact : atser q11EdgeS004G031082P08AtanRatio = q11EdgeS004G031082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P08AtanRatio q11EdgeS004G031082P08AtanDown q11EdgeS004G031082P08AtanUp q11EdgeS004G031082P08AtanH0 q11EdgeS004G031082P08AtanP6 q11EdgeS004G031082P08AtanSeries
    q11EdgeS004G031082P08AtanDown_exact q11EdgeS004G031082P08AtanUp_exact q11EdgeS004G031082P08AtanH0_exact q11EdgeS004G031082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08AtanDown = N3.frac (-328919343) (4294967296) := rfl
  have hBridge5 : q11EdgeS004G031082P08AtanUp = N3.frac (-84203351807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P08AtanH0 = N3.frac (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877) (((385 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e4c1965db35e903
  have hBridge7 : q11EdgeS004G031082P08AtanP6 = N3.frac (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_bc3428700c38281d
  have hInt8 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-328919343 : Int) * 1 < (0 : Int) * 4294967296 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328919342 rfl
  have hBridge11 : q11EdgeS004G031082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-328919343 : Int) * (820752971459865106847785813980708024680862369637998349953140374396868248136174466108265844487114877 : Int) * (((385 * 2 ^ 352 : Nat) : Int) : Int) = (-269961528137876581812998510939254698152857035294753565101671012733391925434511479925706568438041997308365811 : Int) * 4294967296 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) = N3.frac (-269961528137876581812998510939254698152857035294753565101671012733391925434511479925706568438041997308365811) (((385 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082P08AtanDown) = N3.frac (328919343) (4294967296) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-328919343) (4294967296))
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (328919343 : Int) * (1603514787355496962569997960590530534054633436098234929913645277836753845761002181459132934311569777601 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) = N3.frac (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143 : Int) * 1 * (((13 * 2 ^ 416 : Nat) : Int) : Int) = (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat)) = N3.frac (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143) (((13 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-269961528137876581812998510939254698152857035294753565101671012733391925434511479925706568438041997308365811 : Int) * ((13 * 2 ^ 416 : Nat) : Int) - (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143 : Int) * ((385 * 2 ^ 352 : Nat) : Int)) * (((5005 * 2 ^ 416 : Nat) : Int) : Int) = (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543 : Int) * ((385 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) - (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat))) = N3.frac (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543) (((5005 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-269961528137876581812998510939254698152857035294753565101671012733391925434511479925706568438041997308365811 : Int) * ((13 * 2 ^ 416 : Nat) : Int) + (527427030347754768367019320708777195282689155907263916606847251521117536200432172547104786103423688547177036143 : Int) * ((385 * 2 ^ 352 : Nat) : Int)) * (((5005 * 2 ^ 416 : Nat) : Int) : Int) = (-64738845850990136552455681895400569100166625486527203937462976428070446077854240697452701011118506947610031723679297925525692433 : Int) * ((385 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) + (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat))) = N3.frac (-64738845850990136552455681895400569100166625486527203937462976428070446077854240697452701011118506947610031723679297925525692433) (((5005 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-84203351807 : Int) * 4294967296 - (-328919343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge44 : (q11EdgeS004G031082P08AtanUp - q11EdgeS004G031082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-64738845850990136552455681895400569100166625486527203937462976428070446077854240697452701011118506947610031723679297925525692433 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 416 : Nat) : Int)) * (((5005 * 2 ^ 416 : Nat) : Int) : Int) = (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) + (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P08AtanUp - q11EdgeS004G031082P08AtanDown)) = N3.frac (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753) (((5005 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082P08AtanSeries.lo = N3.frac (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543) (((5005 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_a37549cdf1dbcaac
  have hBridge53 : q11EdgeS004G031082P08AtanSeries.hi = N3.frac (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753) (((5005 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_51fee799e34f8bee
  have hInt54 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) = (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) - (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat))) = q11EdgeS004G031082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) = (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082P08AtanDown * q11EdgeS004G031082P08AtanH0) + (((-q11EdgeS004G031082P08AtanDown) * q11EdgeS004G031082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P08AtanUp - q11EdgeS004G031082P08AtanDown)) = q11EdgeS004G031082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_baaec8d76fa525e8 : q11EdgeS004G031082P08AtanShifted.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8c222e114d783b6 : q11EdgeS004G031082P08AtanShifted.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanShifted_exact : atanS q11EdgeS004G031082P08AtanReduced = q11EdgeS004G031082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P08AtanReduced q11EdgeS004G031082P08AtanRatio q11EdgeS004G031082P08AtanIndex q11EdgeS004G031082P08AtanSeries q11EdgeS004G031082P08AtanShifted
    q11EdgeS004G031082P08AtanIndex_exact q11EdgeS004G031082P08AtanRatio_exact q11EdgeS004G031082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P08AtanSeries.lo = N3.frac (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543) (((5005 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_a37549cdf1dbcaac
  have hBridge9 : q11EdgeS004G031082P08AtanSeries.hi = N3.frac (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753) (((5005 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_51fee799e34f8bee
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) + (-64738845850990542671269049666572211705043571244967571608113025021286233350237911957955575343891368218295331359919479251843522543 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) = (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P08AtanSeries.lo) = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 416 : Nat) : Int) + (-64738845850219796548498828893613629273208739599439609816179071894581847607197014769849796561469567874931519994061183968137076753 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) = (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P08AtanSeries.hi) = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P08AtanShifted.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_baaec8d76fa525e8
  have hBridge21 : q11EdgeS004G031082P08AtanShifted.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c8c222e114d783b6
  have hInt22 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) = (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P08AtanSeries.lo) = q11EdgeS004G031082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) = (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P08AtanSeries.hi) = q11EdgeS004G031082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_742231ba1368b793 : q11EdgeS004G031082P08AtanPositive.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b35da40d40c48dd6 : q11EdgeS004G031082P08AtanPositive.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G031082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P08AtanPositive_exact : atanP q11EdgeS004G031082P08AtanMagnitude = q11EdgeS004G031082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P08AtanMagnitude q11EdgeS004G031082P08AtanReduced q11EdgeS004G031082P08AtanShifted q11EdgeS004G031082P08AtanPositive
    q11EdgeS004G031082P08AtanReduced_exact q11EdgeS004G031082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08AtanMagnitude = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hInt5 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (3840216885055870164551 : Int) * 1 ≤ (1 : Int) * 6030117962650000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2189901077594129835449 rfl
  have hBridge8 : q11EdgeS004G031082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P08AtanShifted.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_baaec8d76fa525e8
  have hBridge10 : q11EdgeS004G031082P08AtanShifted.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_c8c222e114d783b6
  have hBridge11 : q11EdgeS004G031082P08AtanPositive.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_742231ba1368b793
  have hBridge12 : q11EdgeS004G031082P08AtanPositive.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b35da40d40c48dd6
  have hInt13 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) = (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G031082P08AtanShifted.lo = q11EdgeS004G031082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) = (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G031082P08AtanShifted.hi = q11EdgeS004G031082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G031082P08AtanValue_exact : atanI q11EdgeS004G031082P08AtanArgument = q11EdgeS004G031082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P08AtanArgument q11EdgeS004G031082P08AtanMagnitude q11EdgeS004G031082P08AtanPositive q11EdgeS004G031082P08AtanValue
    q11EdgeS004G031082P08AtanMagnitude_exact q11EdgeS004G031082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08AtanArgument = N3.frac (3840216885055870164551) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (3840216885055870164551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840216885055870164551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P08AtanPositive.lo = N3.frac (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_742231ba1368b793
  have hBridge10 : q11EdgeS004G031082P08AtanPositive.hi = N3.frac (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279) (((477313995361328125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b35da40d40c48dd6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (623497637122 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) ≤ (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36481667183894500393213650119989499581487251984434659690962002877871283736896165984454578472393744001246067186020922781168210992458459183579136 rfl
  have hInt13 : (45805470680999554952943747987666948032348031840640105659046593819681615033672860553520483977313757276758625684156917956378700312699642573527361 : Int) * 1099511627776 < ((623497637122 : Int)+1) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44294336815011608926960571479229715612388857347504488319772060118915849689318147635054015234900567538358278912251584745999789007541540816420863 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P08AtanPositive.lo) = N3.frac (623497637122) 1099511627776 := root129_rdn_cert (623497637122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((623497637124 : Int)-1) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) < (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36524251916793248437699223307150090288195206234865147457383894906430133228449911352247956406621079314592303594141060593019890205284159406997503 rfl
  have hInt17 : (45805470681073059031200089784985421100270618442985018251919718083339457668225428225917617750604111180008624711162160655417774968055422405273279 : Int) * 1099511627776 ≤ (623497637124 : Int) * ((477313995361328125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44251752082112860882474998292069124905680903097074000553350168090357000197764402267260637300673232225012042504131446934148109794715840593002496 rfl
  have hBridge18 : (rup q11EdgeS004G031082P08AtanPositive.hi) = N3.frac (623497637124) 1099511627776 := root129_rup_cert (623497637124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P08AtanValue.lo = N3.frac (311748818561) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G031082P08AtanValue.hi = N3.frac (155874409281) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (623497637122 : Int) * 549755813888 = (311748818561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P08AtanPositive.lo) = q11EdgeS004G031082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (623497637124 : Int) * 274877906944 = (155874409281 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P08AtanPositive.hi) = q11EdgeS004G031082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P08 : EV := ⟨⟨((2112289081 : Rat) / 1099511627776), ((2112289085 : Rat) / 1099511627776)⟩, ⟨((247949309995 : Rat) / 2199023255552), ((123974654999 : Rat) / 1099511627776)⟩, ⟨((311748818561 : Rat) / 549755813888), ((155874409281 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G031082P08AtU_exact : edge q11EdgeS004G031082P08U q11EdgeS004G031082Y = q11EdgeS004G031082P08 := by
  refine q11Edge082_exact q11EdgeS004G031082P08U q11EdgeS004G031082Y q11EdgeS004G031082P08LogArgument q11EdgeS004G031082P08AtanArgument q11EdgeS004G031082P08LogValue q11EdgeS004G031082P08AtanValue q11EdgeS004G031082P08
    q11EdgeS004G031082P08LogArgument_exact q11EdgeS004G031082P08AtanArgument_exact q11EdgeS004G031082P08LogValue_exact q11EdgeS004G031082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P08U = N3.frac (3840216885055870164551) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (3840216885055870164551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840216885055870164551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P08LogValue.lo = N3.frac (247949309995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082P08LogValue.hi = N3.frac (123974654999) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (247949309995 : Int) * (2199023255552 : Int) = (247949309995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) = N3.frac (247949309995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (123974654999 : Int) * (1099511627776 : Int) = (123974654999 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) = N3.frac (123974654999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P08AtanValue.lo = N3.frac (311748818561) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G031082P08AtanValue.hi = N3.frac (155874409281) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((247949309995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1951073945557 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1951073945557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3840216885055870164551 : Int) * (-1951073945557 : Int) * (14044699356606124705999738634240000 : Int) = (-7492547109720568952334438405349907 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) - (1 : Rat))) = N3.frac (-7492547109720568952334438405349907) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (311748818561 : Int) * (5486210686174267463281147904 : Int) = (2937315860374377851166640625 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.lo) = N3.frac (2937315860374377851166640625) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7492547109720568952334438405349907 : Int) * 5486210686174267463281147904 + (2937315860374377851166640625 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (26981492837838346652161594650093 : Int) * 14044699356606124705999738634240000 * 5486210686174267463281147904 := rfl
  have hBridge57 : ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.lo)) = N3.frac (26981492837838346652161594650093) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((123974654999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-975536972777 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) - (1 : Rat)) = N3.frac (-975536972777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3840216885055870164551 : Int) * (-975536972777 : Int) * (7022349678303062352999869317120000 : Int) = (-3746273554854524150839635397428127 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) - (1 : Rat))) = N3.frac (-3746273554854524150839635397428127) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (155874409281 : Int) * (2743105343087133731640573952 : Int) = (1468657930191899955241640625 : Int) * 1277357965282692449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.hi) = N3.frac (1468657930191899955241640625) (2743105343087133731640573952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2743105343087133731640573952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3746273554854524150839635397428127 : Int) * 2743105343087133731640573952 + (1468657930191899955241640625 : Int) * 7022349678303062352999869317120000) * (7022349678303062352999869317120000 : Int) = (13490746436739734578964602571873 : Int) * 7022349678303062352999869317120000 * 2743105343087133731640573952 := rfl
  have hBridge77 : ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.hi)) = N3.frac (13490746436739734578964602571873) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2112289081 : Int) * 14044699356606124705999738634240000 ≤ (26981492837838346652161594650093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13071283698463171896756642846343168 rfl
  have hInt80 : (26981492837838346652161594650093 : Int) * 1099511627776 < ((2112289081 : Int)+1) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973415658142952809243095787896831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.lo))) = N3.frac (2112289081) 1099511627776 := root129_rdn_cert (2112289081 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2112289085 : Int)-1) * 7022349678303062352999869317120000 < (13490746436739734578964602571873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5062507125362585570505887945064447 rfl
  have hInt84 : (13490746436739734578964602571873 : Int) * 1099511627776 ≤ (2112289085 : Int) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1959842552940476782493981372055552 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.hi))) = N3.frac (2112289085) 1099511627776 := root129_rup_cert (2112289085 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P08.g.lo = N3.frac (2112289081) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2112289081 : Int) * 1099511627776 = (2112289081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.lo))) = q11EdgeS004G031082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P08.g.hi = N3.frac (2112289085) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2112289085 : Int) * 1099511627776 = (2112289085 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P08AtanValue.hi))) = q11EdgeS004G031082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P08.l.lo = N3.frac (247949309995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (247949309995 : Int) * 2199023255552 = (247949309995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.lo) = q11EdgeS004G031082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P08.l.hi = N3.frac (123974654999) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (123974654999 : Int) * 1099511627776 = (123974654999 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P08LogValue.hi) = q11EdgeS004G031082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P08.a.lo = N3.frac (311748818561) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (311748818561 : Int) * 549755813888 = (311748818561 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G031082P08AtanValue.lo = q11EdgeS004G031082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P08.a.hi = N3.frac (155874409281) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (155874409281 : Int) * 274877906944 = (155874409281 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G031082P08AtanValue.hi = q11EdgeS004G031082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P08_exact : edge (q11EdgeS004G031082X - pinnedEdge 8) q11EdgeS004G031082Y = q11EdgeS004G031082P08 := by
  rw [q11EdgeS004G031082P08U_exact]
  exact q11EdgeS004G031082P08AtU_exact

end Li2Lean.P0.Q11Data
end
