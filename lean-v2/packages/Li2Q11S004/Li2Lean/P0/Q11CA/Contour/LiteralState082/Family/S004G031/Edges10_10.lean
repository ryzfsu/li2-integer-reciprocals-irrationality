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
def q11EdgeS004G031082F01U : Rat := ((21403888907692891338301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082F01LogArgument : Rat := ((494488783016332979903736914660706550829566601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082F01AtanArgument : Rat := ((21403888907692891338301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082F01U_exact : q11EdgeS004G031082X + frequencyEdge 1 = q11EdgeS004G031082F01U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 2 + (3 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (21403888907692891338301 : Int) * 6386789826413462245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G031082X + frequencyEdge 1) = N3.frac (21403888907692891338301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082F01U = N3.frac (21403888907692891338301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21403888907692891338301 : Int) * 6386789826413462245000 = (21403888907692891338301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X + frequencyEdge 1) = q11EdgeS004G031082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082F01LogArgument_exact : q11EdgeS004G031082F01U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082F01LogArgument := by
  have hBridge1 : q11EdgeS004G031082F01U = N3.frac (21403888907692891338301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21403888907692891338301 : Int) * (21403888907692891338301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (458126460372858793108714414660706550829566601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082F01U * q11EdgeS004G031082F01U) = N3.frac (458126460372858793108714414660706550829566601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01U ^ 2) = (q11EdgeS004G031082F01U * q11EdgeS004G031082F01U) := pow_two q11EdgeS004G031082F01U
  have hBridge8 : (q11EdgeS004G031082F01U ^ 2) = N3.frac (458126460372858793108714414660706550829566601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((458126460372858793108714414660706550829566601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082F01U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082F01LogArgument = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 = (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082F01U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082F01AtanArgument_exact : q11EdgeS004G031082F01U / q11EdgeS004G031082Y = q11EdgeS004G031082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G031082F01U = N3.frac (21403888907692891338301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21403888907692891338301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (21403888907692891338301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082F01U / q11EdgeS004G031082Y) = N3.frac (21403888907692891338301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082F01AtanArgument = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21403888907692891338301 : Int) * 6030117962650000000000 = (21403888907692891338301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082F01U / q11EdgeS004G031082Y) = q11EdgeS004G031082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082F01LogK : Int := 4
def q11EdgeS004G031082F01LogDown : Rat := ((416524971263 : Rat) / 549755813888)
def q11EdgeS004G031082F01LogUp : Rat := ((833049942527 : Rat) / 1099511627776)
def q11EdgeS004G031082F01LogY : Rat := ((-133230842625 : Rat) / 966280785151)
theorem q11EdgeS004G031082F01LogK_exact : logRed q11EdgeS004G031082F01LogArgument = q11EdgeS004G031082F01LogK := by
  have hBridge1 : q11EdgeS004G031082F01LogArgument = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6333447251487078363530792102064957615006599 : Int) * 494488783016332979903736914660706550829566601 + (76777037885729645777816807485937973709650437 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082F01LogArgument.num = (494488783016332979903736914660706550829566601 : Int) ∧ q11EdgeS004G031082F01LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-6333447251487078363530792102064957615006599) (76777037885729645777816807485937973709650437) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 494488783016332979903736914660706550829566601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (494488783016332979903736914660706550829566601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 494488783016332979903736914660706550829566601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (652657348588456051132371036288647040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (494488783016332979903736914660706550829566601 : Int) * 1 * (652657348588456051132371036288647040400000000 : Int) = (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082F01LogArgument / pow2z (4 : Int)) = N3.frac (494488783016332979903736914660706550829566601) (652657348588456051132371036288647040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (652657348588456051132371036288647040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652657348588456051132371036288647040399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (494488783016332979903736914660706550829566601 : Int) * 3 ≤ (4 : Int) * 652657348588456051132371036288647040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1127163045304825264818273401172468509111300197 rfl
  have hBridge42 : (q11EdgeS004G031082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (652657348588456051132371036288647040400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652657348588456051132371036288647040399999999 rfl
  have hInt45 : (2 : Int) * 652657348588456051132371036288647040400000000 ≤ (494488783016332979903736914660706550829566601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178151651872086837446468671404825571688699803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G031082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 494488783016332979903736914660706550829566601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G031082F01LogDown_exact : rdn (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK) = q11EdgeS004G031082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogArgument = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (652657348588456051132371036288647040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494488783016332979903736914660706550829566601 : Int) * 1 * (652657348588456051132371036288647040400000000 : Int) = (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK) = N3.frac (494488783016332979903736914660706550829566601) (652657348588456051132371036288647040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (652657348588456051132371036288647040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (833049942526 : Int) * 652657348588456051132371036288647040400000000 ≤ (494488783016332979903736914660706550829566601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476677305491861825488981097363256563713509376 rfl
  have hInt18 : (494488783016332979903736914660706550829566601 : Int) * 1099511627776 < ((833049942526 : Int)+1) * 652657348588456051132371036288647040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175980043096594225643389938925390476686490623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK)) = N3.frac (833049942526) 1099511627776 := root129_rdn_cert (833049942526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F01LogDown = N3.frac (416524971263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833049942526 : Int) * 549755813888 = (416524971263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK)) = q11EdgeS004G031082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F01LogUp_exact : rup (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK) = q11EdgeS004G031082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G031082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogArgument = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (652657348588456051132371036288647040400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (494488783016332979903736914660706550829566601 : Int) * 1 * (652657348588456051132371036288647040400000000 : Int) = (494488783016332979903736914660706550829566601 : Int) * 40791084286778503195773189768040440025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK) = N3.frac (494488783016332979903736914660706550829566601) (652657348588456051132371036288647040400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (652657348588456051132371036288647040400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((833049942527 : Int)-1) * 652657348588456051132371036288647040400000000 < (494488783016332979903736914660706550829566601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476677305491861825488981097363256563713509375 rfl
  have hInt18 : (494488783016332979903736914660706550829566601 : Int) * 1099511627776 ≤ (833049942527 : Int) * 652657348588456051132371036288647040400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175980043096594225643389938925390476686490624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK)) = N3.frac (833049942527) 1099511627776 := root129_rup_cert (833049942527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F01LogUp = N3.frac (833049942527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (833049942527 : Int) * 1099511627776 = (833049942527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082F01LogArgument / pow2z q11EdgeS004G031082F01LogK)) = q11EdgeS004G031082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F01LogY_exact : logCoordinate q11EdgeS004G031082F01LogDown = q11EdgeS004G031082F01LogY := by
  have hBridge1 : q11EdgeS004G031082F01LogDown = N3.frac (416524971263) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((416524971263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-133230842625 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082F01LogDown - (1 : Rat)) = N3.frac (-133230842625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((416524971263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (966280785151 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082F01LogDown + (1 : Rat)) = N3.frac (966280785151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-133230842625 : Int) * 549755813888 * (966280785151 : Int) = (-133230842625 : Int) * 549755813888 * (966280785151 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082F01LogDown - (1 : Rat)) / (q11EdgeS004G031082F01LogDown + (1 : Rat))) = N3.frac (-133230842625) (966280785151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082F01LogDown = ((q11EdgeS004G031082F01LogDown - (1 : Rat)) / (q11EdgeS004G031082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082F01LogDown = N3.frac (-133230842625) (966280785151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt23 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-133230842625 : Int) * 966280785151 = (-133230842625 : Int) * 966280785151 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082F01LogDown = q11EdgeS004G031082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082F01LogH0 : Rat := ((54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452 : Rat) / 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077)
def q11EdgeS004G031082F01LogH1 : Rat := ((59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477 : Rat) / 175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431)
def q11EdgeS004G031082F01LogH2 : Rat := ((63541263426937545750444291613158518895601615818180759865603684470307398752 : Rat) / 313386865519182828354440271516872880067424973202577532131199626402712384385)
def q11EdgeS004G031082F01LogH3 : Rat := ((9733724628504227864841884853534986708684595469111 : Rat) / 67128060462034288458758663225281881405754913971277)
def q11EdgeS004G031082F01LogH4 : Rat := ((10430438230111470895036436 : Rat) / 92436157019451269187187299)
def q11EdgeS004G031082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F01LogP1 : Rat := ((17750457426567516890625 : Rat) / 933698555752033022092801)
def q11EdgeS004G031082F01LogP2 : Rat := ((315078738852385914287471997483644668212890625 : Rat) / 871792993013432317646216405523141316957856025601)
def q11EdgeS004G031082F01LogP3 : Rat := ((5592791740015860776257409251439587684828486389853570713043212890625 : Rat) / 813991858491383969751792913030838649525779151175526057483635393253798401)
def q11EdgeS004G031082F01LogP4 : Rat := ((99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625 : Rat) / 760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201)
def q11EdgeS004G031082F01LogP5 : Rat := ((1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625 : Rat) / 709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001)
def q11EdgeS004G031082F01LogP6 : Rat := ((31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625 : Rat) / 662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801)
theorem q11EdgeS004G031082F01LogH6_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 6 0 = q11EdgeS004G031082F01LogH6 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082F01LogH5_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 5 1 = q11EdgeS004G031082F01LogH5 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 933698555752033022092801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH6)) = q11EdgeS004G031082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 5 0 q11EdgeS004G031082F01LogH6 q11EdgeS004G031082F01LogH5 q11EdgeS004G031082F01LogH6_exact hBridge32
theorem q11EdgeS004G031082F01LogH4_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 4 2 = q11EdgeS004G031082F01LogH4 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH4 = N3.frac (10430438230111470895036436) (92436157019451269187187299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10270684113272363243020811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (1 : Int) * (10270684113272363243020811 : Int) = (17750457426567516890625 : Int) * 933698555752033022092801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH5) = N3.frac (17750457426567516890625) (10270684113272363243020811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10270684113272363243020811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92436157019451269187187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10270684113272363243020811 + (17750457426567516890625 : Int) * 9) * (92436157019451269187187299 : Int) = (10430438230111470895036436 : Int) * 9 * 10270684113272363243020811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH5)) = N3.frac (10430438230111470895036436) (92436157019451269187187299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92436157019451269187187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92436157019451269187187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10430438230111470895036436 : Int) * 92436157019451269187187299 = (10430438230111470895036436 : Int) * 92436157019451269187187299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH5)) = q11EdgeS004G031082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 4 1 q11EdgeS004G031082F01LogH5 q11EdgeS004G031082F01LogH4 q11EdgeS004G031082F01LogH5_exact hBridge32
theorem q11EdgeS004G031082F01LogH3_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 3 3 = q11EdgeS004G031082F01LogH3 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH3 = N3.frac (9733724628504227864841884853534986708684595469111) (67128060462034288458758663225281881405754913971277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH4 = N3.frac (10430438230111470895036436) (92436157019451269187187299) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92436157019451269187187299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9589722923147755494108380460754554486536416281611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (10430438230111470895036436 : Int) * (9589722923147755494108380460754554486536416281611 : Int) = (20571672193781767247643484682918888878311312500 : Int) * 933698555752033022092801 * 92436157019451269187187299 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH4) = N3.frac (20571672193781767247643484682918888878311312500) (9589722923147755494108380460754554486536416281611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9589722923147755494108380460754554486536416281611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67128060462034288458758663225281881405754913971277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9589722923147755494108380460754554486536416281611 + (20571672193781767247643484682918888878311312500 : Int) * 7) * (67128060462034288458758663225281881405754913971277 : Int) = (9733724628504227864841884853534986708684595469111 : Int) * 7 * 9589722923147755494108380460754554486536416281611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH4)) = N3.frac (9733724628504227864841884853534986708684595469111) (67128060462034288458758663225281881405754913971277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67128060462034288458758663225281881405754913971277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67128060462034288458758663225281881405754913971277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9733724628504227864841884853534986708684595469111 : Int) * 67128060462034288458758663225281881405754913971277 = (9733724628504227864841884853534986708684595469111 : Int) * 67128060462034288458758663225281881405754913971277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH4)) = q11EdgeS004G031082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 3 2 q11EdgeS004G031082F01LogH4 q11EdgeS004G031082F01LogH3 q11EdgeS004G031082F01LogH4_exact hBridge32
theorem q11EdgeS004G031082F01LogH2_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 2 4 = q11EdgeS004G031082F01LogH2 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH2 = N3.frac (63541263426937545750444291613158518895601615818180759865603684470307398752) (313386865519182828354440271516872880067424973202577532131199626402712384385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH3 = N3.frac (9733724628504227864841884853534986708684595469111) (67128060462034288458758663225281881405754913971277) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67128060462034288458758663225281881405754913971277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62677373103836565670888054303374576013484994640515506426239925280542476877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (9733724628504227864841884853534986708684595469111 : Int) * (62677373103836565670888054303374576013484994640515506426239925280542476877 : Int) = (172778064620196015911247461956788576423324235533050687872751837952984375 : Int) * 933698555752033022092801 * 67128060462034288458758663225281881405754913971277 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH3) = N3.frac (172778064620196015911247461956788576423324235533050687872751837952984375) (62677373103836565670888054303374576013484994640515506426239925280542476877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62677373103836565670888054303374576013484994640515506426239925280542476877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313386865519182828354440271516872880067424973202577532131199626402712384385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62677373103836565670888054303374576013484994640515506426239925280542476877 + (172778064620196015911247461956788576423324235533050687872751837952984375 : Int) * 5) * (313386865519182828354440271516872880067424973202577532131199626402712384385 : Int) = (63541263426937545750444291613158518895601615818180759865603684470307398752 : Int) * 5 * 62677373103836565670888054303374576013484994640515506426239925280542476877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH3)) = N3.frac (63541263426937545750444291613158518895601615818180759865603684470307398752) (313386865519182828354440271516872880067424973202577532131199626402712384385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313386865519182828354440271516872880067424973202577532131199626402712384385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313386865519182828354440271516872880067424973202577532131199626402712384385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63541263426937545750444291613158518895601615818180759865603684470307398752 : Int) * 313386865519182828354440271516872880067424973202577532131199626402712384385 = (63541263426937545750444291613158518895601615818180759865603684470307398752 : Int) * 313386865519182828354440271516872880067424973202577532131199626402712384385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH3)) = q11EdgeS004G031082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 2 3 q11EdgeS004G031082F01LogH3 q11EdgeS004G031082F01LogH2 q11EdgeS004G031082F01LogH3_exact hBridge32
theorem q11EdgeS004G031082F01LogH1_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 1 5 = q11EdgeS004G031082F01LogH1 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH1 = N3.frac (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477) (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH2 = N3.frac (63541263426937545750444291613158518895601615818180759865603684470307398752) (313386865519182828354440271516872880067424973202577532131199626402712384385) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (313386865519182828354440271516872880067424973202577532131199626402712384385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (63541263426937545750444291613158518895601615818180759865603684470307398752 : Int) * (58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477 : Int) = (225577298258033301530125649338891995526834701643257574552917488632411207715862797485933409100000 : Int) * 933698555752033022092801 * 313386865519182828354440271516872880067424973202577532131199626402712384385 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH2) = N3.frac (225577298258033301530125649338891995526834701643257574552917488632411207715862797485933409100000) (58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477 + (225577298258033301530125649338891995526834701643257574552917488632411207715862797485933409100000 : Int) * 3) * (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 : Int) = (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477 : Int) * 3 * 58521772745383520635187037046810911279819569534829370105061533240970590893817860726135054690662477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH2)) = N3.frac (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477) (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477 : Int) * 175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 = (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477 : Int) * 175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH2)) = q11EdgeS004G031082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 1 4 q11EdgeS004G031082F01LogH2 q11EdgeS004G031082F01LogH1 q11EdgeS004G031082F01LogH2_exact hBridge32
theorem q11EdgeS004G031082F01LogH0_exact : hsum (q11EdgeS004G031082F01LogY ^ 2) 0 6 = q11EdgeS004G031082F01LogH0 := by
  have hBridge1 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt2 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge6 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge8 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F01LogH0 = N3.frac (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452) (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F01LogH1 = N3.frac (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477) (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431) := rfl
  have hInt19 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17750457426567516890625 : Int) * (59198504640157620539777413994827587266400073639759142828720285706867824516965449118592854917962477 : Int) * (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) = (350266845443859148201271337983398928034160713194735913001586592204794746129952492423426023497809378184129335469154359375 : Int) * 933698555752033022092801 * 175565318236150561905561111140432733839458708604488110315184599722911772681453582178405164071987431 := rfl
  have hBridge23 : ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH1) = N3.frac (350266845443859148201271337983398928034160713194735913001586592204794746129952492423426023497809378184129335469154359375) (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 + (350266845443859148201271337983398928034160713194735913001586592204794746129952492423426023497809378184129335469154359375 : Int) * 1) * (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) = (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452 : Int) * 1 * 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH1)) = N3.frac (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452) (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452 : Int) * 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 = (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452 : Int) * 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F01LogY ^ 2) * q11EdgeS004G031082F01LogH1)) = q11EdgeS004G031082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 0 5 q11EdgeS004G031082F01LogH1 q11EdgeS004G031082F01LogH0 q11EdgeS004G031082F01LogH1_exact hBridge32
theorem q11EdgeS004G031082F01LogP0_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F01LogP0 := by
  have hBridge1 : q11EdgeS004G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082F01LogP1_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F01LogP1 := by
  have hBridge1 : q11EdgeS004G031082F01LogP1 = N3.frac (17750457426567516890625) (933698555752033022092801) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17750457426567516890625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 1 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP0 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17750457426567516890625 : Int) * 933698555752033022092801 = (17750457426567516890625 : Int) * 933698555752033022092801 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP0 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 0 q11EdgeS004G031082F01LogP0 q11EdgeS004G031082F01LogP1 q11EdgeS004G031082F01LogP0_exact hBridge19
theorem q11EdgeS004G031082F01LogP2_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F01LogP2 := by
  have hBridge1 : q11EdgeS004G031082F01LogP2 = N3.frac (315078738852385914287471997483644668212890625) (871792993013432317646216405523141316957856025601) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP1 = N3.frac (17750457426567516890625) (933698555752033022092801) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (871792993013432317646216405523141316957856025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17750457426567516890625 : Int) * (17750457426567516890625 : Int) * (871792993013432317646216405523141316957856025601 : Int) = (315078738852385914287471997483644668212890625 : Int) * 933698555752033022092801 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP1 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (315078738852385914287471997483644668212890625) (871792993013432317646216405523141316957856025601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (871792993013432317646216405523141316957856025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (871792993013432317646216405523141316957856025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315078738852385914287471997483644668212890625 : Int) * 871792993013432317646216405523141316957856025601 = (315078738852385914287471997483644668212890625 : Int) * 871792993013432317646216405523141316957856025601 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP1 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 1 q11EdgeS004G031082F01LogP1 q11EdgeS004G031082F01LogP2 q11EdgeS004G031082F01LogP1_exact hBridge19
theorem q11EdgeS004G031082F01LogP3_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F01LogP3 := by
  have hBridge1 : q11EdgeS004G031082F01LogP3 = N3.frac (5592791740015860776257409251439587684828486389853570713043212890625) (813991858491383969751792913030838649525779151175526057483635393253798401) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP2 = N3.frac (315078738852385914287471997483644668212890625) (871792993013432317646216405523141316957856025601) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (871792993013432317646216405523141316957856025601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (813991858491383969751792913030838649525779151175526057483635393253798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315078738852385914287471997483644668212890625 : Int) * (17750457426567516890625 : Int) * (813991858491383969751792913030838649525779151175526057483635393253798401 : Int) = (5592791740015860776257409251439587684828486389853570713043212890625 : Int) * 871792993013432317646216405523141316957856025601 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP2 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (5592791740015860776257409251439587684828486389853570713043212890625) (813991858491383969751792913030838649525779151175526057483635393253798401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (813991858491383969751792913030838649525779151175526057483635393253798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (813991858491383969751792913030838649525779151175526057483635393253798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5592791740015860776257409251439587684828486389853570713043212890625 : Int) * 813991858491383969751792913030838649525779151175526057483635393253798401 = (5592791740015860776257409251439587684828486389853570713043212890625 : Int) * 813991858491383969751792913030838649525779151175526057483635393253798401 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP2 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 2 q11EdgeS004G031082F01LogP2 q11EdgeS004G031082F01LogP3 q11EdgeS004G031082F01LogP2_exact hBridge19
theorem q11EdgeS004G031082F01LogP4_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F01LogP4 := by
  have hBridge1 : q11EdgeS004G031082F01LogP4 = N3.frac (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625) (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP3 = N3.frac (5592791740015860776257409251439587684828486389853570713043212890625) (813991858491383969751792913030838649525779151175526057483635393253798401) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (813991858491383969751792913030838649525779151175526057483635393253798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5592791740015860776257409251439587684828486389853570713043212890625 : Int) * (17750457426567516890625 : Int) * (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 : Int) = (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625 : Int) * 813991858491383969751792913030838649525779151175526057483635393253798401 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP3 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625) (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625 : Int) * 760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 = (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625 : Int) * 760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP3 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 3 q11EdgeS004G031082F01LogP3 q11EdgeS004G031082F01LogP4 q11EdgeS004G031082F01LogP3_exact hBridge19
theorem q11EdgeS004G031082F01LogP5_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F01LogP5 := by
  have hBridge1 : q11EdgeS004G031082F01LogP5 = N3.frac (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625) (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP4 = N3.frac (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625) (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99274611676810001051907439230661434133537057383042150398348843313413305342197418212890625 : Int) * (17750457426567516890625 : Int) * (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 : Int) = (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625 : Int) * 760023022667318449807623857750791055582072331621160650715084847285332349270361827612143567411201 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP4 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625) (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625 : Int) * 709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 = (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625 : Int) * 709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP4 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 4 q11EdgeS004G031082F01LogP4 q11EdgeS004G031082F01LogP5 q11EdgeS004G031082F01LogP4_exact hBridge19
theorem q11EdgeS004G031082F01LogP6_exact : (q11EdgeS004G031082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F01LogP6 := by
  have hBridge1 : q11EdgeS004G031082F01LogP6 = N3.frac (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625) (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801) := rfl
  have hBridge2 : q11EdgeS004G031082F01LogP5 = N3.frac (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625) (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001) := rfl
  have hBridge3 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hInt4 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge8 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge10 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge9.trans hBridge8
  have hInt11 : (709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1762169768108238414099725745372419469544943855132576856848616364728472191909907274678339623846113681793212890625 : Int) * (17750457426567516890625 : Int) * (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 : Int) = (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625 : Int) * 709632398602769892906827314937171666548128441983245492316253936364237535445899714577693376941625683376895739878748864001 * 933698555752033022092801 := rfl
  have hBridge15 : (q11EdgeS004G031082F01LogP5 * (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625) (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625 : Int) * 662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 = (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625 : Int) * 662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 := rfl
  have hBridge19 : (q11EdgeS004G031082F01LogP5 * (q11EdgeS004G031082F01LogY ^ 2)) = q11EdgeS004G031082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01LogY ^ 2) 5 q11EdgeS004G031082F01LogP5 q11EdgeS004G031082F01LogP6 q11EdgeS004G031082F01LogP5_exact hBridge19
def q11EdgeS004G031082F01LogPositive : QI := ⟨((1371674253459 : Rat) / 549755813888), ((2743348506949 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082F01LogPositive_exact : logPos q11EdgeS004G031082F01LogArgument q11EdgeS004G031082F01LogK = q11EdgeS004G031082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082F01LogArgument q11EdgeS004G031082F01LogK q11EdgeS004G031082F01LogDown q11EdgeS004G031082F01LogUp q11EdgeS004G031082F01LogY q11EdgeS004G031082F01LogH0 q11EdgeS004G031082F01LogP6 q11EdgeS004G031082F01LogPositive
    q11EdgeS004G031082F01LogDown_exact q11EdgeS004G031082F01LogUp_exact q11EdgeS004G031082F01LogY_exact q11EdgeS004G031082F01LogH0_exact q11EdgeS004G031082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01LogDown = N3.frac (416524971263) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082F01LogUp = N3.frac (833049942527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082F01LogY = N3.frac (-133230842625) (966280785151) := rfl
  have hBridge7 : q11EdgeS004G031082F01LogH0 = N3.frac (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452) (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077) := rfl
  have hBridge8 : q11EdgeS004G031082F01LogP6 = N3.frac (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625) (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (416524971263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416524971262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (966280785151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966280785150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-133230842625 : Int) * 1 < (0 : Int) * 966280785151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133230842624 rfl
  have hBridge16 : q11EdgeS004G031082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082F01LogY) = N3.frac (133230842625) (966280785151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-133230842625) (966280785151))
  have hInt18 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-133230842625 : Int) * (54991961537857140902026974588145617252240050745904638821353139692251084975464230514905816048002986998205101306132816887452 : Int) * (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) = (-7326625373290297719250406394858102922716679129649634798065165643887945234351576882048139494588685406287785009589563274080059749241500 : Int) * 966280785151 * 54641694692413281753825703250162218324205890032709902908351553100046290229334278022482390024505177620020971970663662528077 := rfl
  have hBridge22 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0) = N3.frac (-7326625373290297719250406394858102922716679129649634798065165643887945234351576882048139494588685406287785009589563274080059749241500) (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7326625373290297719250406394858102922716679129649634798065165643887945234351576882048139494588685406287785009589563274080059749241500 : Int) * (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) = (-14653250746580595438500812789716205845433358259299269596130331287775890468703153764096278989177370812575570019179126548160119498483000 : Int) * 1 * 52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) = N3.frac (-14653250746580595438500812789716205845433358259299269596130331287775890468703153764096278989177370812575570019179126548160119498483000) (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (640240975733087151766052302544735134318676337964937852792051272340817664592666707414840696951058214986954091889463536009044459880323863297988027510242461951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133230842625 : Int) * (31279319447189639636885104714725305822450045474080475503519301774062196188165904167545044194106814384589415290975011885166168212890625 : Int) * (640240975733087151766052302544735134318676337964937852792051272340817664592666707414840696951058214986954091889463536009044459880323863297988027510242461951 : Int) = (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 966280785151 * 662582745690257265300813629947440459758922794414607458882094551895307932938431772231854428673181363383215476046745562808625941885226814350156801 := rfl
  have hBridge32 : ((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) = N3.frac (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625) (640240975733087151766052302544735134318676337964937852792051272340817664592666707414840696951058214986954091889463536009044459880323863297988027510242461951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (966280785151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-133230842625 : Int) * (-133230842625 : Int) * (933698555752033022092801 : Int) = (17750457426567516890625 : Int) * 966280785151 * 966280785151 := rfl
  have hBridge37 : (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) = N3.frac (17750457426567516890625) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082F01LogY ^ 2) = (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogY) := pow_two q11EdgeS004G031082F01LogY
  have hBridge39 : (q11EdgeS004G031082F01LogY ^ 2) = N3.frac (17750457426567516890625) (933698555752033022092801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 933698555752033022092801 - (17750457426567516890625 : Int) * 1) * (933698555752033022092801 : Int) = (915948098325465505202176 : Int) * 1 * 933698555752033022092801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2)) = N3.frac (915948098325465505202176) (933698555752033022092801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (640240975733087151766052302544735134318676337964937852792051272340817664592666707414840696951058214986954091889463536009044459880323863297988027510242461951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (933698555752033022092801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (628069413388385018880034945510864515600891783601278767007931331379902459364546210202025706764744486123438226463416463266688060863393479515817514750051352576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (915948098325465505202176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 933698555752033022092801 * (628069413388385018880034945510864515600891783601278767007931331379902459364546210202025706764744486123438226463416463266688060863393479515817514750051352576 : Int) = (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 640240975733087151766052302544735134318676337964937852792051272340817664592666707414840696951058214986954091889463536009044459880323863297988027510242461951 * (915948098325465505202176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))) = N3.frac (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625) (628069413388385018880034945510864515600891783601278767007931331379902459364546210202025706764744486123438226463416463266688060863393479515817514750051352576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (628069413388385018880034945510864515600891783601278767007931331379902459364546210202025706764744486123438226463416463266688060863393479515817514750051352576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * (314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 : Int) = (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 1 * 628069413388385018880034945510864515600891783601278767007931331379902459364546210202025706764744486123438226463416463266688060863393479515817514750051352576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2)))) = N3.frac (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625) (314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G031082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G031082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((833049942527 : Int) * 549755813888 - (416524971263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (833049942526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (416524971263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (833049942526 : Int) = (1 : Int) * 1099511627776 * (416524971263 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) / q11EdgeS004G031082F01LogDown) = N3.frac (1) (833049942526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14653250746580595438500812789716205845433358259299269596130331287775890468703153764096278989177370812575570019179126548160119498483000 : Int) * 314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 - (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627) * (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) = (-6710808578129239523020948908892244540317449657040129702477009553734385661742621506824702545515926209834395884025943958991614552999374500228703267710042082125 : Int) * 52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 * 314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) = N3.frac (-6710808578129239523020948908892244540317449657040129702477009553734385661742621506824702545515926209834395884025943958991614552999374500228703267710042082125) (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6710808578129239523020948908892244540317449657040129702477009553734385661742621506824702545515926209834395884025943958991614552999374500228703267710042082125 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) * (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Int) = (28768659142079271430164175809551487054042314878064277056493781112906272997042377913019199422895498102488247060069288935560680811508839618290273506853809884246589023628417359 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogK : Rat) * L2.lo)) = N3.frac (28768659142079271430164175809551487054042314878064277056493781112906272997042377913019199422895498102488247060069288935560680811508839618290273506853809884246589023628417359) (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14653250746580595438500812789716205845433358259299269596130331287775890468703153764096278989177370812575570019179126548160119498483000 : Int) * 314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 + (4167370086685624876992301531454212740135838200481309348394547728309963767307406465537025415623714939713318613872660391280078329145908355712890625 : Int) * 52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627) * (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) = (-6710808577487464529671362677835430104473500895059210619602887914081625311582887086659361949823224295828343783310092892455224852742242437540233380930256925875 : Int) * 52799219649366335336067282834571480890429546889385690054494917124642997377245946019602007462949873160938578332899047566175541142184627 * 314034706694192509440017472755432257800445891800639383503965665689951229682273105101012853382372243061719113231708231633344030431696739757908757375025676288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) = N3.frac (-6710808577487464529671362677835430104473500895059210619602887914081625311582887086659361949823224295828343783310092892455224852742242437540233380930256925875) (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (833049942526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6710808577487464529671362677835430104473500895059210619602887914081625311582887086659361949823224295828343783310092892455224852742242437540233380930256925875 : Int) * 833049942526 + (1 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) * (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) = (-6710808577458437851700374006169282501397652358918579085102790625337375951346269866894794255397269480213711125785154737113844294640959577380132842183510226099 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 * 833049942526 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) / q11EdgeS004G031082F01LogDown)) = N3.frac (-6710808577458437851700374006169282501397652358918579085102790625337375951346269866894794255397269480213711125785154737113844294640959577380132842183510226099) (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6710808577458437851700374006169282501397652358918579085102790625337375951346269866894794255397269480213711125785154737113844294640959577380132842183510226099 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176) * (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Int) = (28768659142399134592880706415051123385518203454443206076792145877630816873936171526911951721661060563383688457298750544800630870080550709423219705746162203902692108798928561 : Int) * 24180672415452823226881345402168283850634333668649232529805356258126244685535029092777989710442662715752371718841533835767490343240648961358974317876977074176 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) / q11EdgeS004G031082F01LogDown)) + ((q11EdgeS004G031082F01LogK : Rat) * L2.hi)) = N3.frac (28768659142399134592880706415051123385518203454443206076792145877630816873936171526911951721661060563383688457298750544800630870080550709423219705746162203902692108798928561) (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2743348506918 : Int) * 11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 ≤ (28768659142079271430164175809551487054042314878064277056493781112906272997042377913019199422895498102488247060069288935560680811508839618290273506853809884246589023628417359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4455102222736287740841314921962056512666291412885990861202168227524746007924533259657811948019154907959155313736454598771158337229274881209642123003252745375696164784963584 rfl
  have hInt115 : (28768659142079271430164175809551487054042314878064277056493781112906272997042377913019199422895498102488247060069288935560680811508839618290273506853809884246589023628417359 : Int) * 1099511627776 < ((2743348506918 : Int)+1) * 11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7075140895288930854130029740784508281222913408056521903635743501394399903070487174139065774932096463306433312572717953226737067224312155571179828804235254624303835215036415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogK : Rat) * L2.lo))) = N3.frac (2743348506918) 1099511627776 := root129_rdn_cert (2743348506918 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2743348506949 : Int)-1) * 11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 < (28768659142399134592880706415051123385518203454443206076792145877630816873936171526911951721661060563383688457298750544800630870080550709423219705746162203902692108798928561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10241075386011850007929015636648465806389697680430595569351318702579139761087648150240937050828730975772647083979209107962899640800418944547130751549996454060034389847310335 rfl
  have hInt119 : (28768659142399134592880706415051123385518203454443206076792145877630816873936171526911951721661060563383688457298750544800630870080550709423219705746162203902692108798928561 : Int) * 1099511627776 ≤ (2743348506949 : Int) * 11530243118025218594971344662746564793889204820942512764837911728919145910995020433796877722951251371265588626309172551997895404453587036780821951807488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1289167732013368587042329026098098987499507140511917195486593026340006149907372283555940672122520395492941542329963444034995763653168092233691200257491545939965610152689664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) / q11EdgeS004G031082F01LogDown)) + ((q11EdgeS004G031082F01LogK : Rat) * L2.hi))) = N3.frac (2743348506949) 1099511627776 := root129_rup_cert (2743348506949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082F01LogPositive.lo = N3.frac (1371674253459) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G031082F01LogPositive.hi = N3.frac (2743348506949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2743348506918 : Int) * 549755813888 = (1371674253459 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogK : Rat) * L2.lo))) = q11EdgeS004G031082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2743348506949 : Int) * 1099511627776 = (2743348506949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082F01LogY * q11EdgeS004G031082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F01LogY) * q11EdgeS004G031082F01LogP6) / ((1 : Rat) - (q11EdgeS004G031082F01LogY ^ 2))))) + ((q11EdgeS004G031082F01LogUp - q11EdgeS004G031082F01LogDown) / q11EdgeS004G031082F01LogDown)) + ((q11EdgeS004G031082F01LogK : Rat) * L2.hi))) = q11EdgeS004G031082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082F01LogValue : QI := ⟨((1371674253459 : Rat) / 549755813888), ((2743348506949 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G031082F01LogValue_exact : logI q11EdgeS004G031082F01LogArgument = q11EdgeS004G031082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082F01LogArgument q11EdgeS004G031082F01LogK q11EdgeS004G031082F01LogPositive q11EdgeS004G031082F01LogValue q11EdgeS004G031082F01LogK_exact q11EdgeS004G031082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01LogArgument = N3.frac (494488783016332979903736914660706550829566601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (494488783016332979903736914660706550829566601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494488783016332979903736914660706550829566600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F01LogPositive.lo = N3.frac (1371674253459) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G031082F01LogPositive.hi = N3.frac (2743348506949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G031082F01LogValue.lo = N3.frac (1371674253459) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G031082F01LogValue.hi = N3.frac (2743348506949) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1371674253459 : Int) * 549755813888 = (1371674253459 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G031082F01LogPositive.lo = q11EdgeS004G031082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2743348506949 : Int) * 1099511627776 = (2743348506949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G031082F01LogPositive.hi = q11EdgeS004G031082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082F01AtanMagnitude : Rat := ((21403888907692891338301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082F01AtanReduced : Rat := ((6030117962650000000000 : Rat) / 21403888907692891338301)
def q11EdgeS004G031082F01AtanRatio : Rat := ((2716582942907108661699 : Rat) / 91645673593421565353204)
def q11EdgeS004G031082F01AtanDown : Rat := ((32591986249 : Rat) / 1099511627776)
def q11EdgeS004G031082F01AtanUp : Rat := ((16295993125 : Rat) / 549755813888)
def q11EdgeS004G031082F01AtanIndex : Nat := 1
theorem q11EdgeS004G031082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082F01AtanArgument = q11EdgeS004G031082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082F01AtanArgument = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (21403888907692891338301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21403888907692891338301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082F01AtanMagnitude = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21403888907692891338301 : Int) * 6030117962650000000000 = (21403888907692891338301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082F01AtanArgument = q11EdgeS004G031082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082F01AtanMagnitude = q11EdgeS004G031082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G031082F01AtanMagnitude = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (21403888907692891338301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15373770945042891338300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (21403888907692891338301 : Int) = (6030117962650000000000 : Int) * 1 * (21403888907692891338301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082F01AtanMagnitude) = N3.frac (6030117962650000000000) (21403888907692891338301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082F01AtanReduced = N3.frac (6030117962650000000000) (21403888907692891338301) := rfl
  have hInt14 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 21403888907692891338301 = (6030117962650000000000 : Int) * 21403888907692891338301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082F01AtanMagnitude) = q11EdgeS004G031082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082F01AtanIndex_exact : atIdx q11EdgeS004G031082F01AtanReduced = q11EdgeS004G031082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G031082F01AtanReduced = N3.frac (6030117962650000000000) (21403888907692891338301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (21403888907692891338301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21403888907692891338300 rfl
  have hInt12 : (1 : Int) * 21403888907692891338301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26837054793507108661699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (21403888907692891338301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21403888907692891338300 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6030117962650000000000 : Int) * 8 < (3 : Int) * 21403888907692891338301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15970723021878674014902 rfl
  have hBridge25 : q11EdgeS004G031082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G031082F01AtanIndex]
theorem q11EdgeS004G031082F01AtanRatio_exact : (q11EdgeS004G031082F01AtanReduced - (q11EdgeS004G031082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082F01AtanReduced * ((q11EdgeS004G031082F01AtanIndex : Rat) / 4)) = q11EdgeS004G031082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G031082F01AtanReduced = N3.frac (6030117962650000000000) (21403888907692891338301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G031082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G031082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85615555630771565353204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (1 : Int) * 21403888907692891338301) * (85615555630771565353204 : Int) = (2716582942907108661699 : Int) * 21403888907692891338301 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082F01AtanReduced - ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2716582942907108661699) (85615555630771565353204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (21403888907692891338301 : Int) = (1507529490662500000000 : Int) * 21403888907692891338301 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082F01AtanReduced * ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1507529490662500000000) (21403888907692891338301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21403888907692891338301 + (1507529490662500000000 : Int) * 1) * (21403888907692891338301 : Int) = (22911418398355391338301 : Int) * 1 * 21403888907692891338301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082F01AtanReduced * ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22911418398355391338301) (21403888907692891338301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (85615555630771565353204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21403888907692891338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91645673593421565353204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22911418398355391338301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2716582942907108661699 : Int) * 21403888907692891338301 * (91645673593421565353204 : Int) = (2716582942907108661699 : Int) * 85615555630771565353204 * (22911418398355391338301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F01AtanReduced - ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F01AtanReduced * ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2716582942907108661699) (91645673593421565353204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082F01AtanRatio = N3.frac (2716582942907108661699) (91645673593421565353204) := rfl
  have hInt35 : (91645673593421565353204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (91645673593421565353204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2716582942907108661699 : Int) * 91645673593421565353204 = (2716582942907108661699 : Int) * 91645673593421565353204 := rfl
  have hBridge38 : ((q11EdgeS004G031082F01AtanReduced - ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F01AtanReduced * ((q11EdgeS004G031082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082F01AtanDown_exact : rdn q11EdgeS004G031082F01AtanRatio = q11EdgeS004G031082F01AtanDown := by
  have hBridge1 : q11EdgeS004G031082F01AtanRatio = N3.frac (2716582942907108661699) (91645673593421565353204) := rfl
  have hInt2 : 0 < (91645673593421565353204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32591986249 : Int) * 91645673593421565353204 ≤ (2716582942907108661699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7173443334696799659628 rfl
  have hInt4 : (2716582942907108661699 : Int) * 1099511627776 < ((32591986249 : Int)+1) * 91645673593421565353204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84472230258724765693575 rfl
  have hBridge5 : (rdn q11EdgeS004G031082F01AtanRatio) = N3.frac (32591986249) 1099511627776 := root129_rdn_cert (32591986249 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32591986249 : Int) * 1099511627776 = (32591986249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082F01AtanRatio) = q11EdgeS004G031082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082F01AtanUp_exact : rup q11EdgeS004G031082F01AtanRatio = q11EdgeS004G031082F01AtanUp := by
  have hBridge1 : q11EdgeS004G031082F01AtanRatio = N3.frac (2716582942907108661699) (91645673593421565353204) := rfl
  have hInt2 : 0 < (91645673593421565353204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32591986250 : Int)-1) * 91645673593421565353204 < (2716582942907108661699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173443334696799659627 rfl
  have hInt4 : (2716582942907108661699 : Int) * 1099511627776 ≤ (32591986250 : Int) * 91645673593421565353204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84472230258724765693576 rfl
  have hBridge5 : (rup q11EdgeS004G031082F01AtanRatio) = N3.frac (32591986250) 1099511627776 := root129_rup_cert (32591986250 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F01AtanUp = N3.frac (16295993125) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32591986250 : Int) * 549755813888 = (16295993125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082F01AtanRatio) = q11EdgeS004G031082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082F01AtanH0 : Rat := ((8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G031082F01AtanH1 : Rat := ((2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G031082F01AtanH2 : Rat := ((1223657072025989567212129635485500475718599312789879444349699501023544559093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082F01AtanH3 : Rat := ((144589852367222433732738311973966021063080251039135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082F01AtanH4 : Rat := ((13288623877652025875957927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F01AtanP1 : Rat := ((1062237567655005090001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082F01AtanP2 : Rat := ((1128348650137621515779588203061218110180001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082F01AtanP3 : Rat := ((1198574325588995403224461523060933490038773226268709689315270001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082F01AtanP4 : Rat := ((1273170676267392603100643774565574088724893485186336362659343629270416742068620360001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082F01AtanP5 : Rat := ((1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082F01AtanP6 : Rat := ((1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082F01AtanH6_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 6 0 = q11EdgeS004G031082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082F01AtanH5_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 5 1 = q11EdgeS004G031082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1062237567655005090001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH6)) = q11EdgeS004G031082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 5 0 q11EdgeS004G031082F01AtanH6 q11EdgeS004G031082F01AtanH5 q11EdgeS004G031082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c200487489db93d : q11EdgeS004G031082F01AtanH4 = N3.frac (13288623877652025875957927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanH4_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 4 2 = q11EdgeS004G031082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH4 = N3.frac (13288623877652025875957927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c200487489db93d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1062237567655005090001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1062237567655005090001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH5) = N3.frac (-1062237567655005090001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1062237567655005090001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288623877652025875957927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH5)) = N3.frac (13288623877652025875957927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288623877652025875957927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288623877652025875957927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH5)) = q11EdgeS004G031082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 4 1 q11EdgeS004G031082F01AtanH5 q11EdgeS004G031082F01AtanH4 q11EdgeS004G031082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1009c83108ddd1a0 : q11EdgeS004G031082F01AtanH3 = N3.frac (144589852367222433732738311973966021063080251039135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanH3_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 3 3 = q11EdgeS004G031082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH3 = N3.frac (144589852367222433732738311973966021063080251039135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1009c83108ddd1a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH4 = N3.frac (13288623877652025875957927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c200487489db93d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1062237567655005090001 : Int) * (13288623877652025875957927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14115675505279309918069494992285411836724387927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH4) = N3.frac (-14115675505279309918069494992285411836724387927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14115675505279309918069494992285411836724387927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144589852367222433732738311973966021063080251039135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH4)) = N3.frac (144589852367222433732738311973966021063080251039135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144589852367222433732738311973966021063080251039135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144589852367222433732738311973966021063080251039135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH4)) = q11EdgeS004G031082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 3 2 q11EdgeS004G031082F01AtanH4 q11EdgeS004G031082F01AtanH3 q11EdgeS004G031082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b948dc797568a700 : q11EdgeS004G031082F01AtanH2 = N3.frac (1223657072025989567212129635485500475718599312789879444349699501023544559093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanH2_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 2 4 = q11EdgeS004G031082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH2 = N3.frac (1223657072025989567212129635485500475718599312789879444349699501023544559093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b948dc797568a700
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH3 = N3.frac (144589852367222433732738311973966021063080251039135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1009c83108ddd1a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1062237567655005090001 : Int) * (144589852367222433732738311973966021063080251039135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-153588773086154637819106505868411149969405548984898725714719294448189135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH3) = N3.frac (-153588773086154637819106505868411149969405548984898725714719294448189135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-153588773086154637819106505868411149969405548984898725714719294448189135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223657072025989567212129635485500475718599312789879444349699501023544559093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH3)) = N3.frac (1223657072025989567212129635485500475718599312789879444349699501023544559093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223657072025989567212129635485500475718599312789879444349699501023544559093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223657072025989567212129635485500475718599312789879444349699501023544559093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH3)) = q11EdgeS004G031082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 2 3 q11EdgeS004G031082F01AtanH3 q11EdgeS004G031082F01AtanH2 q11EdgeS004G031082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9961d9c28d46554f : q11EdgeS004G031082F01AtanH1 = N3.frac (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanH1_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 1 5 = q11EdgeS004G031082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH1 = N3.frac (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9961d9c28d46554f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH2 = N3.frac (1223657072025989567212129635485500475718599312789879444349699501023544559093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b948dc797568a700
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062237567655005090001 : Int) * (1223657072025989567212129635485500475718599312789879444349699501023544559093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1299814511832732529235538992769582899654727073094382981212928430996578774752267642279744327929093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH2) = N3.frac (-1299814511832732529235538992769582899654727073094382981212928430996578774752267642279744327929093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1299814511832732529235538992769582899654727073094382981212928430996578774752267642279744327929093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH2)) = N3.frac (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH2)) = q11EdgeS004G031082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 1 4 q11EdgeS004G031082F01AtanH2 q11EdgeS004G031082F01AtanH1 q11EdgeS004G031082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b8c86a4c52d9fc9 : q11EdgeS004G031082F01AtanH0 = N3.frac (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanH0_exact : hsum (-q11EdgeS004G031082F01AtanDown ^ 2) 0 6 = q11EdgeS004G031082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge8 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (-1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F01AtanH0 = N3.frac (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b8c86a4c52d9fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F01AtanH1 = N3.frac (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9961d9c28d46554f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1062237567655005090001 : Int) * (2465765211976818412637014531633063109466468996248839566307620128603667204501887567634241466083816187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2619228441178583615632555157720491153193376058179696907467588870489319088175940728494755539436035230695693239575475646187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH1) = N3.frac (-2619228441178583615632555157720491153193376058179696907467588870489319088175940728494755539436035230695693239575475646187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2619228441178583615632555157720491153193376058179696907467588870489319088175940728494755539436035230695693239575475646187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH1)) = N3.frac (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F01AtanDown ^ 2)) * q11EdgeS004G031082F01AtanH1)) = q11EdgeS004G031082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F01AtanDown ^ 2) 0 5 q11EdgeS004G031082F01AtanH1 q11EdgeS004G031082F01AtanH0 q11EdgeS004G031082F01AtanH1_exact hBridge33
theorem q11EdgeS004G031082F01AtanP0_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b37679ebd6cff62 : q11EdgeS004G031082F01AtanP1 = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP1_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP1 = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b37679ebd6cff62
  have hBridge2 : q11EdgeS004G031082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP0 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1062237567655005090001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1062237567655005090001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP0 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 0 q11EdgeS004G031082F01AtanP0 q11EdgeS004G031082F01AtanP1 q11EdgeS004G031082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_40787f58b0578693 : q11EdgeS004G031082F01AtanP2 = N3.frac (1128348650137621515779588203061218110180001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP2_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP2 = N3.frac (1128348650137621515779588203061218110180001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40787f58b0578693
  have hBridge2 : q11EdgeS004G031082F01AtanP1 = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b37679ebd6cff62
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1062237567655005090001 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1128348650137621515779588203061218110180001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP1 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1128348650137621515779588203061218110180001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128348650137621515779588203061218110180001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1128348650137621515779588203061218110180001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP1 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 1 q11EdgeS004G031082F01AtanP1 q11EdgeS004G031082F01AtanP2 q11EdgeS004G031082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_60f3755fb144c6fd : q11EdgeS004G031082F01AtanP3 = N3.frac (1198574325588995403224461523060933490038773226268709689315270001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP3_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP3 = N3.frac (1198574325588995403224461523060933490038773226268709689315270001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f3755fb144c6fd
  have hBridge2 : q11EdgeS004G031082F01AtanP2 = N3.frac (1128348650137621515779588203061218110180001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_40787f58b0578693
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128348650137621515779588203061218110180001 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1198574325588995403224461523060933490038773226268709689315270001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP2 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1198574325588995403224461523060933490038773226268709689315270001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1198574325588995403224461523060933490038773226268709689315270001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1198574325588995403224461523060933490038773226268709689315270001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP2 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 2 q11EdgeS004G031082F01AtanP2 q11EdgeS004G031082F01AtanP3 q11EdgeS004G031082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a46de726583bea6 : q11EdgeS004G031082F01AtanP4 = N3.frac (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP4_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP4 = N3.frac (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a46de726583bea6
  have hBridge2 : q11EdgeS004G031082F01AtanP3 = N3.frac (1198574325588995403224461523060933490038773226268709689315270001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60f3755fb144c6fd
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1198574325588995403224461523060933490038773226268709689315270001 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP3 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP3 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 3 q11EdgeS004G031082F01AtanP3 q11EdgeS004G031082F01AtanP4 q11EdgeS004G031082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_edd0a2b04e1fcdf3 : q11EdgeS004G031082F01AtanP5 = N3.frac (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP5_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP5 = N3.frac (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edd0a2b04e1fcdf3
  have hBridge2 : q11EdgeS004G031082F01AtanP4 = N3.frac (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a46de726583bea6
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1273170676267392603100643774565574088724893485186336362659343629270416742068620360001 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP4 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP4 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 4 q11EdgeS004G031082F01AtanP4 q11EdgeS004G031082F01AtanP5 q11EdgeS004G031082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_896b94db60d7c0dd : q11EdgeS004G031082F01AtanP6 = N3.frac (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanP6_exact : (q11EdgeS004G031082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G031082F01AtanP6 = N3.frac (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_896b94db60d7c0dd
  have hBridge2 : q11EdgeS004G031082F01AtanP5 = N3.frac (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edd0a2b04e1fcdf3
  have hBridge3 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32591986249 : Int) * (32591986249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1062237567655005090001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F01AtanDown ^ 2) = (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanDown) := pow_two q11EdgeS004G031082F01AtanDown
  have hBridge10 : (q11EdgeS004G031082F01AtanDown ^ 2) = N3.frac (1062237567655005090001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1352409722367953033546582025963770749185737198699966896108505636052299814764893134359560239387356025450001 : Int) * (1062237567655005090001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F01AtanP5 * (q11EdgeS004G031082F01AtanDown ^ 2)) = N3.frac (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F01AtanP5 * (q11EdgeS004G031082F01AtanDown ^ 2)) = q11EdgeS004G031082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F01AtanDown ^ 2) 5 q11EdgeS004G031082F01AtanP5 q11EdgeS004G031082F01AtanP6 q11EdgeS004G031082F01AtanP5_exact hBridge19
def q11EdgeS004G031082F01AtanSeries : QI := ⟨((4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151 : Rat) / (45045 * 2 ^ 520)), ((4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G031082F01AtanShifted : QI := ⟨((4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F01AtanPositive : QI := ⟨((19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F01AtanValue : QI := ⟨((1425169492017 : Rat) / 1099511627776), ((1425169492019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3804a6a725a78bf4 : q11EdgeS004G031082F01AtanSeries.lo = N3.frac (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfd5663b8462bf1e : q11EdgeS004G031082F01AtanSeries.hi = N3.frac (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanSeries_exact : atser q11EdgeS004G031082F01AtanRatio = q11EdgeS004G031082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082F01AtanRatio q11EdgeS004G031082F01AtanDown q11EdgeS004G031082F01AtanUp q11EdgeS004G031082F01AtanH0 q11EdgeS004G031082F01AtanP6 q11EdgeS004G031082F01AtanSeries
    q11EdgeS004G031082F01AtanDown_exact q11EdgeS004G031082F01AtanUp_exact q11EdgeS004G031082F01AtanH0_exact q11EdgeS004G031082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01AtanDown = N3.frac (32591986249) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082F01AtanUp = N3.frac (16295993125) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082F01AtanH0 = N3.frac (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b8c86a4c52d9fc9
  have hBridge7 : q11EdgeS004G031082F01AtanP6 = N3.frac (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_896b94db60d7c0dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32591986249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32591986249 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32591986249 : Int) * (8944876599129959679542127375832715653399237196095079775050767081542854691200178798663226393576241550694708797645994588901653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (291531295117845531239561462049346323499914988802220156525012613998546581799801368712373214201410726553344385529937579211411082589369597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) = N3.frac (291531295117845531239561462049346323499914988802220156525012613998546581799801368712373214201410726553344385529937579211411082589369597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32591986249 : Int) * (1436580413961115161042639172002006602903153291384183390002846231827254790794463150570217828003093375131495380938874551530540001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) = N3.frac (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat)) = N3.frac (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((291531295117845531239561462049346323499914988802220156525012613998546581799801368712373214201410726553344385529937579211411082589369597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) - ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat))) = N3.frac (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((291531295117845531239561462049346323499914988802220156525012613998546581799801368712373214201410726553344385529937579211411082589369597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46821009097403392949407116396558145002226775551532395223066968458575354284992514788721755959211466411748696022366816093019401616136446249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4581716228617524746113787290762000314076011653798405248882582952957574884167899570089260261297391686433621842760003233742520902780253412518453325764808839156721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) + ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat))) = N3.frac (4581716228617524746113787290762000314076011653798405248882582952957574884167899570089260261297391686433621842760003233742520902780253412518453325764808839156721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16295993125 : Int) * 1099511627776 - (32591986249 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G031082F01AtanUp - q11EdgeS004G031082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4581716228617524746113787290762000314076011653798405248882582952957574884167899570089260261297391686433621842760003233742520902780253412518453325764808839156721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) + ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F01AtanUp - q11EdgeS004G031082F01AtanDown)) = N3.frac (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082F01AtanSeries.lo = N3.frac (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3804a6a725a78bf4
  have hBridge52 : q11EdgeS004G031082F01AtanSeries.hi = N3.frac (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfd5663b8462bf1e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) - ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat))) = q11EdgeS004G031082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanH0) + ((q11EdgeS004G031082F01AtanDown * q11EdgeS004G031082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F01AtanUp - q11EdgeS004G031082F01AtanDown)) = q11EdgeS004G031082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f47fcaa99d8a613b : q11EdgeS004G031082F01AtanShifted.lo = N3.frac (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f653b04387774c6 : q11EdgeS004G031082F01AtanShifted.hi = N3.frac (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanShifted_exact : atanS q11EdgeS004G031082F01AtanReduced = q11EdgeS004G031082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082F01AtanReduced q11EdgeS004G031082F01AtanRatio q11EdgeS004G031082F01AtanIndex q11EdgeS004G031082F01AtanSeries q11EdgeS004G031082F01AtanShifted
    q11EdgeS004G031082F01AtanIndex_exact q11EdgeS004G031082F01AtanRatio_exact q11EdgeS004G031082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082F01AtanSeries.lo = N3.frac (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3804a6a725a78bf4
  have hBridge9 : q11EdgeS004G031082F01AtanSeries.hi = N3.frac (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfd5663b8462bf1e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4581716228617524745789317697716994800936620337170257304017151398385455385272045478671333056102393558947780073962667771509102439345251376993828872564983266651151 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G031082F01AtanSeries.lo) = N3.frac (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4581716228758143909562771160824584361292044830040850852218926578448025609414224440064396603655710874846116838600897637854884664108578866582926866576430680134641 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G031082F01AtanSeries.hi) = N3.frac (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082F01AtanShifted.lo = N3.frac (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f47fcaa99d8a613b
  have hBridge21 : q11EdgeS004G031082F01AtanShifted.hi = N3.frac (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f653b04387774c6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G031082F01AtanSeries.lo) = q11EdgeS004G031082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G031082F01AtanSeries.hi) = q11EdgeS004G031082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7f820f1986a45fb3 : q11EdgeS004G031082F01AtanPositive.lo = N3.frac (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9146effe9433c8e2 : q11EdgeS004G031082F01AtanPositive.hi = N3.frac (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F01AtanPositive_exact : atanP q11EdgeS004G031082F01AtanMagnitude = q11EdgeS004G031082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082F01AtanMagnitude q11EdgeS004G031082F01AtanReduced q11EdgeS004G031082F01AtanShifted q11EdgeS004G031082F01AtanPositive
    q11EdgeS004G031082F01AtanReduced_exact q11EdgeS004G031082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01AtanMagnitude = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (21403888907692891338301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15373770945042891338300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082F01AtanShifted.lo = N3.frac (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f47fcaa99d8a613b
  have hBridge24 : q11EdgeS004G031082F01AtanShifted.hi = N3.frac (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f653b04387774c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4049153955655334439238699086410587175691746569040390135253345837993771300244543967733540628016639975489779062898900191805181542047285277764638931238305654889570058709002848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F01AtanShifted.hi) = N3.frac (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4049153955641923950720682435857058115807981900159430156608624149422077363294971159666974509752492719328451942723364504666172587321070225652118698659942746554453920526899378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F01AtanShifted.lo) = N3.frac (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082F01AtanPositive.lo = N3.frac (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f820f1986a45fb3
  have hBridge46 : q11EdgeS004G031082F01AtanPositive.hi = N3.frac (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9146effe9433c8e2
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F01AtanShifted.hi) = q11EdgeS004G031082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F01AtanShifted.lo) = q11EdgeS004G031082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082F01AtanValue_exact : atanI q11EdgeS004G031082F01AtanArgument = q11EdgeS004G031082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082F01AtanArgument q11EdgeS004G031082F01AtanMagnitude q11EdgeS004G031082F01AtanPositive q11EdgeS004G031082F01AtanValue
    q11EdgeS004G031082F01AtanMagnitude_exact q11EdgeS004G031082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01AtanArgument = N3.frac (21403888907692891338301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (21403888907692891338301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21403888907692891338301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F01AtanPositive.lo = N3.frac (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f820f1986a45fb3
  have hBridge10 : q11EdgeS004G031082F01AtanPositive.hi = N3.frac (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9146effe9433c8e2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1425169492017 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13172719948622318037972507383367999540109175645433094141907311032313985015156035576670676814263749143387058115537867337333391231678952981030986802527238160072957197164899991552 rfl
  have hInt13 : (19112219022805162490734269541454811281237686244891536422634436488678845853940157684875065319683247375996897763098952902605047673412446817642464840740309289253914861023143164127 : Int) * 1099511627776 < ((1425169492017 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1572268044645853015501905605991920841050688450967891202320174935275049670748820955801013316618286132499110953114727002527627900431987771977731549999106031927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G031082F01AtanPositive.lo) = N3.frac (1425169492017) 1099511627776 := root129_rdn_cert (1425169492017 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1425169492019 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13172720096131421087759514873605434426657291175314453667198296053029074461668604628080128293295016114338408730002952163728151955567767197780071562602472589213317128443444330495 rfl
  have hInt17 : (19112219022818572979326011131974681196388822978719296003184957497732544717610867922779576611376918914820583333928898766123487473481924841454290168979226901354074590967878354721 : Int) * 1099511627776 ≤ (1425169492019 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1572267897136749965714898115754485954502572921086531677029189914559960224236251904391561837587019161547760338649642176132867176543173555228646789923871602786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G031082F01AtanPositive.hi) = N3.frac (1425169492019) 1099511627776 := root129_rup_cert (1425169492019 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082F01AtanValue.lo = N3.frac (1425169492017) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082F01AtanValue.hi = N3.frac (1425169492019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1425169492017 : Int) * 1099511627776 = (1425169492017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082F01AtanPositive.lo) = q11EdgeS004G031082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1425169492019 : Int) * 1099511627776 = (1425169492019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082F01AtanPositive.hi) = q11EdgeS004G031082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082F01 : EV := ⟨⟨((2257672344085 : Rat) / 1099511627776), ((2257672344139 : Rat) / 1099511627776)⟩, ⟨((1371674253459 : Rat) / 1099511627776), ((2743348506949 : Rat) / 2199023255552)⟩, ⟨((1425169492017 : Rat) / 1099511627776), ((1425169492019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G031082F01AtU_exact : edge q11EdgeS004G031082F01U q11EdgeS004G031082Y = q11EdgeS004G031082F01 := by
  refine q11Edge082_exact q11EdgeS004G031082F01U q11EdgeS004G031082Y q11EdgeS004G031082F01LogArgument q11EdgeS004G031082F01AtanArgument q11EdgeS004G031082F01LogValue q11EdgeS004G031082F01AtanValue q11EdgeS004G031082F01
    q11EdgeS004G031082F01LogArgument_exact q11EdgeS004G031082F01AtanArgument_exact q11EdgeS004G031082F01LogValue_exact q11EdgeS004G031082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F01U = N3.frac (21403888907692891338301) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (21403888907692891338301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21403888907692891338301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082F01LogValue.lo = N3.frac (1371674253459) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G031082F01LogValue.hi = N3.frac (2743348506949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1371674253459 : Int) * (1099511627776 : Int) = (1371674253459 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) = N3.frac (1371674253459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2743348506949 : Int) * (2199023255552 : Int) = (2743348506949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) = N3.frac (2743348506949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082F01AtanValue.lo = N3.frac (1425169492017) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082F01AtanValue.hi = N3.frac (1425169492019) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1371674253459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (272162625683 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) - (1 : Rat)) = N3.frac (272162625683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (540180744484850950230759178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21403888907692891338301 : Int) * (272162625683 : Int) * (540180744484850950230759178240000 : Int) = (448102969611148932648154460321891 : Int) * 6386789826413462245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) - (1 : Rat))) = N3.frac (448102969611148932648154460321891) (540180744484850950230759178240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (1425169492017 : Int) * (10972421372348534926562295808 : Int) = (13428031490050761686195390625 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.lo) = N3.frac (13428031490050761686195390625) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (540180744484850950230759178240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7022349678303062352999869317120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((448102969611148932648154460321891 : Int) * 10972421372348534926562295808 + (13428031490050761686195390625 : Int) * 540180744484850950230759178240000) * (7022349678303062352999869317120000 : Int) = (14419278758577423603591057984184583 : Int) * 540180744484850950230759178240000 * 10972421372348534926562295808 := rfl
  have hBridge57 : ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.lo)) = N3.frac (14419278758577423603591057984184583) (7022349678303062352999869317120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2743348506949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (544325251397 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) - (1 : Rat)) = N3.frac (544325251397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21403888907692891338301 : Int) * (544325251397 : Int) * (14044699356606124705999738634240000 : Int) = (11650677210553392804990495599856497 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) - (1 : Rat))) = N3.frac (11650677210553392804990495599856497) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (844032413257579609735561216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (1425169492019 : Int) * (844032413257579609735561216 : Int) = (1032925499236123523448359375 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.hi) = N3.frac (1032925499236123523448359375) (844032413257579609735561216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (844032413257579609735561216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14044699356606124705999738634240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((11650677210553392804990495599856497 : Int) * 844032413257579609735561216 + (1032925499236123523448359375 : Int) * 14044699356606124705999738634240000) * (14044699356606124705999738634240000 : Int) = (28838557517842488235171195599856497 : Int) * 14044699356606124705999738634240000 * 844032413257579609735561216 := rfl
  have hBridge77 : ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.hi)) = N3.frac (28838557517842488235171195599856497) (14044699356606124705999738634240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7022349678303062352999869317120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2257672344085 : Int) * 7022349678303062352999869317120000 ≤ (14419278758577423603591057984184583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343100977557230347813497138577408 rfl
  have hInt80 : (14419278758577423603591057984184583 : Int) * 1099511627776 < ((2257672344085 : Int)+1) * 7022349678303062352999869317120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679248700745832005186372178542591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.lo))) = N3.frac (2257672344085) 1099511627776 := root129_rdn_cert (2257672344085 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14044699356606124705999738634240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2257672344139 : Int)-1) * 14044699356606124705999738634240000 < (28838557517842488235171195599856497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12386442064824772846362378394140671 rfl
  have hInt84 : (28838557517842488235171195599856497 : Int) * 1099511627776 ≤ (2257672344139 : Int) * 14044699356606124705999738634240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1658257291781351859637360240099328 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.hi))) = N3.frac (2257672344139) 1099511627776 := root129_rup_cert (2257672344139 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082F01.g.lo = N3.frac (2257672344085) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2257672344085 : Int) * 1099511627776 = (2257672344085 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.lo))) = q11EdgeS004G031082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082F01.g.hi = N3.frac (2257672344139) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2257672344139 : Int) * 1099511627776 = (2257672344139 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F01AtanValue.hi))) = q11EdgeS004G031082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082F01.l.lo = N3.frac (1371674253459) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1371674253459 : Int) * 1099511627776 = (1371674253459 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.lo) = q11EdgeS004G031082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082F01.l.hi = N3.frac (2743348506949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2743348506949 : Int) * 2199023255552 = (2743348506949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F01LogValue.hi) = q11EdgeS004G031082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082F01.a.lo = N3.frac (1425169492017) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1425169492017 : Int) * 1099511627776 = (1425169492017 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082F01AtanValue.lo = q11EdgeS004G031082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082F01.a.hi = N3.frac (1425169492019) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1425169492019 : Int) * 1099511627776 = (1425169492019 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G031082F01AtanValue.hi = q11EdgeS004G031082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082F01_exact : edge (q11EdgeS004G031082X + frequencyEdge 1) q11EdgeS004G031082Y = q11EdgeS004G031082F01 := by
  rw [q11EdgeS004G031082F01U_exact]
  exact q11EdgeS004G031082F01AtU_exact

end Li2Lean.P0.Q11Data
end
