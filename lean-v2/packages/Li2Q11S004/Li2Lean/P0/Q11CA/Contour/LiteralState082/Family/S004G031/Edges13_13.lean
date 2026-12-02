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
def q11EdgeS004G031082F04U : Rat := ((40564258386933278073301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082F04LogArgument : Rat := ((1681821381125360977614633531866476426729036601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082F04AtanArgument : Rat := ((40564258386933278073301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082F04U_exact : q11EdgeS004G031082X + frequencyEdge 4 = q11EdgeS004G031082F04U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 2 + (9 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (40564258386933278073301 : Int) * 6386789826413462245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G031082X + frequencyEdge 4) = N3.frac (40564258386933278073301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082F04U = N3.frac (40564258386933278073301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40564258386933278073301 : Int) * 6386789826413462245000 = (40564258386933278073301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X + frequencyEdge 4) = q11EdgeS004G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082F04LogArgument_exact : q11EdgeS004G031082F04U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082F04LogArgument := by
  have hBridge1 : q11EdgeS004G031082F04U = N3.frac (40564258386933278073301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40564258386933278073301 : Int) * (40564258386933278073301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (1645459058481886790819611031866476426729036601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082F04U * q11EdgeS004G031082F04U) = N3.frac (1645459058481886790819611031866476426729036601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04U ^ 2) = (q11EdgeS004G031082F04U * q11EdgeS004G031082F04U) := pow_two q11EdgeS004G031082F04U
  have hBridge8 : (q11EdgeS004G031082F04U ^ 2) = N3.frac (1645459058481886790819611031866476426729036601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1645459058481886790819611031866476426729036601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082F04U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082F04LogArgument = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 = (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082F04U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082F04AtanArgument_exact : q11EdgeS004G031082F04U / q11EdgeS004G031082Y = q11EdgeS004G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G031082F04U = N3.frac (40564258386933278073301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40564258386933278073301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (40564258386933278073301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082F04U / q11EdgeS004G031082Y) = N3.frac (40564258386933278073301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082F04AtanArgument = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40564258386933278073301 : Int) * 6030117962650000000000 = (40564258386933278073301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082F04U / q11EdgeS004G031082Y) = q11EdgeS004G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082F04LogK : Int := 5
def q11EdgeS004G031082F04LogDown : Rat := ((1416656204353 : Rat) / 1099511627776)
def q11EdgeS004G031082F04LogUp : Rat := ((708328102177 : Rat) / 549755813888)
def q11EdgeS004G031082F04LogY : Rat := ((317144576577 : Rat) / 2516167832129)
theorem q11EdgeS004G031082F04LogK_exact : logRed q11EdgeS004G031082F04LogArgument = q11EdgeS004G031082F04LogK := by
  have hBridge1 : q11EdgeS004G031082F04LogArgument = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12709892441300319414160709964447684560476599 : Int) * 1681821381125360977614633531866476426729036601 + (524030415796300752967519484200179590153205307 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082F04LogArgument.num = (1681821381125360977614633531866476426729036601 : Int) ∧ q11EdgeS004G031082F04LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-12709892441300319414160709964447684560476599) (524030415796300752967519484200179590153205307) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1681821381125360977614633531866476426729036601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1681821381125360977614633531866476426729036601 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1681821381125360977614633531866476426729036601 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2610629394353824204529484145154588161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1681821381125360977614633531866476426729036601 : Int) * 1 * (2610629394353824204529484145154588161600000000 : Int) = (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082F04LogArgument / pow2z (6 : Int)) = N3.frac (1681821381125360977614633531866476426729036601) (2610629394353824204529484145154588161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2610629394353824204529484145154588161600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2610629394353824204529484145154588161599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1681821381125360977614633531866476426729036601 : Int) * 3 ≤ (4 : Int) * 2610629394353824204529484145154588161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5397053434039213885274035985018923366212890197 rfl
  have hBridge42 : (q11EdgeS004G031082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2610629394353824204529484145154588161600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2610629394353824204529484145154588161599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1681821381125360977614633531866476426729036601 : Int) * 3 < (2 : Int) * 2610629394353824204529484145154588161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175794645331565476215067694709747043012890196 rfl
  have hBridge46 : (q11EdgeS004G031082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1681821381125360977614633531866476426729036601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G031082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G031082F04LogDown_exact : rdn (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK) = q11EdgeS004G031082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogArgument = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305314697176912102264742072577294080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681821381125360977614633531866476426729036601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK) = N3.frac (1681821381125360977614633531866476426729036601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1305314697176912102264742072577294080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1416656204353 : Int) * 1305314697176912102264742072577294080800000000 ≤ (1681821381125360977614633531866476426729036601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796227873177132584325582720792934727392229376 rfl
  have hInt18 : (1681821381125360977614633531866476426729036601 : Int) * 1099511627776 < ((1416656204353 : Int)+1) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509086823999779517939159351784359353407770623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK)) = N3.frac (1416656204353) 1099511627776 := root129_rdn_cert (1416656204353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F04LogDown = N3.frac (1416656204353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416656204353 : Int) * 1099511627776 = (1416656204353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK)) = q11EdgeS004G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F04LogUp_exact : rup (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK) = q11EdgeS004G031082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogArgument = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1305314697176912102264742072577294080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681821381125360977614633531866476426729036601 : Int) * 1 * (1305314697176912102264742072577294080800000000 : Int) = (1681821381125360977614633531866476426729036601 : Int) * 40791084286778503195773189768040440025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK) = N3.frac (1681821381125360977614633531866476426729036601) (1305314697176912102264742072577294080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1305314697176912102264742072577294080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1416656204354 : Int)-1) * 1305314697176912102264742072577294080800000000 < (1681821381125360977614633531866476426729036601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796227873177132584325582720792934727392229375 rfl
  have hInt18 : (1681821381125360977614633531866476426729036601 : Int) * 1099511627776 ≤ (1416656204354 : Int) * 1305314697176912102264742072577294080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509086823999779517939159351784359353407770624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK)) = N3.frac (1416656204354) 1099511627776 := root129_rup_cert (1416656204354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F04LogUp = N3.frac (708328102177) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416656204354 : Int) * 549755813888 = (708328102177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082F04LogArgument / pow2z q11EdgeS004G031082F04LogK)) = q11EdgeS004G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F04LogY_exact : logCoordinate q11EdgeS004G031082F04LogDown = q11EdgeS004G031082F04LogY := by
  have hBridge1 : q11EdgeS004G031082F04LogDown = N3.frac (1416656204353) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1416656204353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (317144576577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082F04LogDown - (1 : Rat)) = N3.frac (317144576577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1416656204353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2516167832129 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082F04LogDown + (1 : Rat)) = N3.frac (2516167832129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317144576577 : Int) * 1099511627776 * (2516167832129 : Int) = (317144576577 : Int) * 1099511627776 * (2516167832129 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082F04LogDown - (1 : Rat)) / (q11EdgeS004G031082F04LogDown + (1 : Rat))) = N3.frac (317144576577) (2516167832129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082F04LogDown = ((q11EdgeS004G031082F04LogDown - (1 : Rat)) / (q11EdgeS004G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082F04LogDown = N3.frac (317144576577) (2516167832129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt23 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317144576577 : Int) * 2516167832129 = (317144576577 : Int) * 2516167832129 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082F04LogDown = q11EdgeS004G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082F04LogH0 : Rat := ((562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316 : Rat) / 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055)
def q11EdgeS004G031082F04LogH1 : Rat := ((89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327 : Rat) / 265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565)
def q11EdgeS004G031082F04LogH2 : Rat := ((2823526029052702957698552162318784726612993831809181314152095175119441924256 : Rat) / 13957265004162583245800736200686123269753323137316366989224280871720990889655)
def q11EdgeS004G031082F04LogH3 : Rat := ((63775722013871269615617486409842794229263994440785 : Rat) / 440911177231260966226308194967852852349784353063691)
def q11EdgeS004G031082F04LogH4 : Rat := ((70547332295918108324731412 : Rat) / 626778955384634400942591459)
def q11EdgeS004G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F04LogP1 : Rat := ((100580682452204617036929 : Rat) / 6331100559440751524672641)
def q11EdgeS004G031082F04LogP2 : Rat := ((10116473682551221774735291680671617603749751041 : Rat) / 40082834293750996929664381360713895668162213914881)
def q11EdgeS004G031082F04LogP3 : Rat := ((1017521827000769493418372088860044436388950444783626061829630853193089 : Rat) / 253768454621137877196377021830656786722787693405752127076805106758563470721)
def q11EdgeS004G031082F04LogP4 : Rat := ((102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681 : Rat) / 1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161)
def q11EdgeS004G031082F04LogP5 : Rat := ((10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649 : Rat) / 10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201)
def q11EdgeS004G031082F04LogP6 : Rat := ((1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921 : Rat) / 64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841)
theorem q11EdgeS004G031082F04LogH6_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 6 0 = q11EdgeS004G031082F04LogH6 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082F04LogH5_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 5 1 = q11EdgeS004G031082F04LogH5 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6331100559440751524672641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH6)) = q11EdgeS004G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 5 0 q11EdgeS004G031082F04LogH6 q11EdgeS004G031082F04LogH5 q11EdgeS004G031082F04LogH6_exact hBridge32
theorem q11EdgeS004G031082F04LogH4_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 4 2 = q11EdgeS004G031082F04LogH4 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH4 = N3.frac (70547332295918108324731412) (626778955384634400942591459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69642106153848266771399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (1 : Int) * (69642106153848266771399051 : Int) = (100580682452204617036929 : Int) * 6331100559440751524672641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH5) = N3.frac (100580682452204617036929) (69642106153848266771399051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69642106153848266771399051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (626778955384634400942591459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69642106153848266771399051 + (100580682452204617036929 : Int) * 9) * (626778955384634400942591459 : Int) = (70547332295918108324731412 : Int) * 9 * 69642106153848266771399051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH5)) = N3.frac (70547332295918108324731412) (626778955384634400942591459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (626778955384634400942591459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (626778955384634400942591459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70547332295918108324731412 : Int) * 626778955384634400942591459 = (70547332295918108324731412 : Int) * 626778955384634400942591459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH5)) = q11EdgeS004G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 4 1 q11EdgeS004G031082F04LogH5 q11EdgeS004G031082F04LogH4 q11EdgeS004G031082F04LogH5_exact hBridge32
theorem q11EdgeS004G031082F04LogH3_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 3 3 = q11EdgeS004G031082F04LogH3 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH3 = N3.frac (63775722013871269615617486409842794229263994440785) (440911177231260966226308194967852852349784353063691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH4 = N3.frac (70547332295918108324731412) (626778955384634400942591459) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (626778955384634400942591459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (70547332295918108324731412 : Int) * (440911177231260966226308194967852852349784353063691 : Int) = (788410980833988726144887128720958179294801145972 : Int) * 6331100559440751524672641 * 626778955384634400942591459 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH4) = N3.frac (788410980833988726144887128720958179294801145972) (440911177231260966226308194967852852349784353063691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440911177231260966226308194967852852349784353063691 + (788410980833988726144887128720958179294801145972 : Int) * 7) * (440911177231260966226308194967852852349784353063691 : Int) = (63775722013871269615617486409842794229263994440785 : Int) * 7 * 440911177231260966226308194967852852349784353063691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH4)) = N3.frac (63775722013871269615617486409842794229263994440785) (440911177231260966226308194967852852349784353063691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63775722013871269615617486409842794229263994440785 : Int) * 440911177231260966226308194967852852349784353063691 = (63775722013871269615617486409842794229263994440785 : Int) * 440911177231260966226308194967852852349784353063691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH4)) = q11EdgeS004G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 3 2 q11EdgeS004G031082F04LogH4 q11EdgeS004G031082F04LogH3 q11EdgeS004G031082F04LogH4_exact hBridge32
theorem q11EdgeS004G031082F04LogH2_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 2 4 = q11EdgeS004G031082F04LogH2 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH2 = N3.frac (2823526029052702957698552162318784726612993831809181314152095175119441924256) (13957265004162583245800736200686123269753323137316366989224280871720990889655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH3 = N3.frac (63775722013871269615617486409842794229263994440785) (440911177231260966226308194967852852349784353063691) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (440911177231260966226308194967852852349784353063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2791453000832516649160147240137224653950664627463273397844856174344198177931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (63775722013871269615617486409842794229263994440785 : Int) * (2791453000832516649160147240137224653950664627463273397844856174344198177931 : Int) = (6414605644037261707680984436312014532465840869181583261447800155048749265 : Int) * 6331100559440751524672641 * 440911177231260966226308194967852852349784353063691 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH3) = N3.frac (6414605644037261707680984436312014532465840869181583261447800155048749265) (2791453000832516649160147240137224653950664627463273397844856174344198177931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2791453000832516649160147240137224653950664627463273397844856174344198177931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13957265004162583245800736200686123269753323137316366989224280871720990889655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2791453000832516649160147240137224653950664627463273397844856174344198177931 + (6414605644037261707680984436312014532465840869181583261447800155048749265 : Int) * 5) * (13957265004162583245800736200686123269753323137316366989224280871720990889655 : Int) = (2823526029052702957698552162318784726612993831809181314152095175119441924256 : Int) * 5 * 2791453000832516649160147240137224653950664627463273397844856174344198177931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH3)) = N3.frac (2823526029052702957698552162318784726612993831809181314152095175119441924256) (13957265004162583245800736200686123269753323137316366989224280871720990889655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13957265004162583245800736200686123269753323137316366989224280871720990889655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13957265004162583245800736200686123269753323137316366989224280871720990889655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2823526029052702957698552162318784726612993831809181314152095175119441924256 : Int) * 13957265004162583245800736200686123269753323137316366989224280871720990889655 = (2823526029052702957698552162318784726612993831809181314152095175119441924256 : Int) * 13957265004162583245800736200686123269753323137316366989224280871720990889655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH3)) = q11EdgeS004G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 2 3 q11EdgeS004G031082F04LogH3 q11EdgeS004G031082F04LogH2 q11EdgeS004G031082F04LogH3_exact hBridge32
theorem q11EdgeS004G031082F04LogH1_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 1 5 = q11EdgeS004G031082F04LogH1 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH1 = N3.frac (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327) (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH2 = N3.frac (2823526029052702957698552162318784726612993831809181314152095175119441924256) (13957265004162583245800736200686123269753323137316366989224280871720990889655) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13957265004162583245800736200686123269753323137316366989224280871720990889655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (2823526029052702957698552162318784726612993831809181314152095175119441924256 : Int) * (88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855 : Int) = (283992174923684184090315933426326318754656181670909734544798486907009035363818709925913360772849824 : Int) * 6331100559440751524672641 * 13957265004162583245800736200686123269753323137316366989224280871720990889655 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH2) = N3.frac (283992174923684184090315933426326318754656181670909734544798486907009035363818709925913360772849824) (88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855 + (283992174923684184090315933426326318754656181670909734544798486907009035363818709925913360772849824 : Int) * 3) * (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 : Int) = (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327 : Int) * 3 * 88364848276116553945217828961803916454491203582332639724453786652377284493542562564385836117228428855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH2)) = N3.frac (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327) (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327 : Int) * 265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 = (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327 : Int) * 265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH2)) = q11EdgeS004G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 1 4 q11EdgeS004G031082F04LogH2 q11EdgeS004G031082F04LogH1 q11EdgeS004G031082F04LogH2_exact hBridge32
theorem q11EdgeS004G031082F04LogH0_exact : hsum (q11EdgeS004G031082F04LogY ^ 2) 0 6 = q11EdgeS004G031082F04LogH0 := by
  have hBridge1 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt2 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge6 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge8 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F04LogH0 = N3.frac (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316) (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F04LogH1 = N3.frac (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327) (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565) := rfl
  have hInt19 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100580682452204617036929 : Int) * (89216824800887606497488776762082895410755172127345368928088182113098311599634018694163576199546978327 : Int) * (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) = (2991163041564016586400407311130550512930128075371449197855927949138727792521647236057829408845789319397367542447135373879261 : Int) * 6331100559440751524672641 * 265094544828349661835653486885411749363473610746997919173361359957131853480627687693157508351685286565 := rfl
  have hBridge23 : ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH1) = N3.frac (2991163041564016586400407311130550512930128075371449197855927949138727792521647236057829408845789319397367542447135373879261) (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 + (2991163041564016586400407311130550512930128075371449197855927949138727792521647236057829408845789319397367542447135373879261 : Int) * 1) * (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) = (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316 : Int) * 1 * 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH1)) = N3.frac (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316) (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316 : Int) * 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 = (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316 : Int) * 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F04LogY ^ 2) * q11EdgeS004G031082F04LogH1)) = q11EdgeS004G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 0 5 q11EdgeS004G031082F04LogH1 q11EdgeS004G031082F04LogH0 q11EdgeS004G031082F04LogH1_exact hBridge32
theorem q11EdgeS004G031082F04LogP0_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F04LogP0 := by
  have hBridge1 : q11EdgeS004G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082F04LogP1_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F04LogP1 := by
  have hBridge1 : q11EdgeS004G031082F04LogP1 = N3.frac (100580682452204617036929) (6331100559440751524672641) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (100580682452204617036929 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 1 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP0 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100580682452204617036929 : Int) * 6331100559440751524672641 = (100580682452204617036929 : Int) * 6331100559440751524672641 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP0 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 0 q11EdgeS004G031082F04LogP0 q11EdgeS004G031082F04LogP1 q11EdgeS004G031082F04LogP0_exact hBridge19
theorem q11EdgeS004G031082F04LogP2_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F04LogP2 := by
  have hBridge1 : q11EdgeS004G031082F04LogP2 = N3.frac (10116473682551221774735291680671617603749751041) (40082834293750996929664381360713895668162213914881) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP1 = N3.frac (100580682452204617036929) (6331100559440751524672641) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40082834293750996929664381360713895668162213914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100580682452204617036929 : Int) * (100580682452204617036929 : Int) * (40082834293750996929664381360713895668162213914881 : Int) = (10116473682551221774735291680671617603749751041 : Int) * 6331100559440751524672641 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP1 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (10116473682551221774735291680671617603749751041) (40082834293750996929664381360713895668162213914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40082834293750996929664381360713895668162213914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40082834293750996929664381360713895668162213914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10116473682551221774735291680671617603749751041 : Int) * 40082834293750996929664381360713895668162213914881 = (10116473682551221774735291680671617603749751041 : Int) * 40082834293750996929664381360713895668162213914881 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP1 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 1 q11EdgeS004G031082F04LogP1 q11EdgeS004G031082F04LogP2 q11EdgeS004G031082F04LogP1_exact hBridge19
theorem q11EdgeS004G031082F04LogP3_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F04LogP3 := by
  have hBridge1 : q11EdgeS004G031082F04LogP3 = N3.frac (1017521827000769493418372088860044436388950444783626061829630853193089) (253768454621137877196377021830656786722787693405752127076805106758563470721) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP2 = N3.frac (10116473682551221774735291680671617603749751041) (40082834293750996929664381360713895668162213914881) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (40082834293750996929664381360713895668162213914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253768454621137877196377021830656786722787693405752127076805106758563470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10116473682551221774735291680671617603749751041 : Int) * (100580682452204617036929 : Int) * (253768454621137877196377021830656786722787693405752127076805106758563470721 : Int) = (1017521827000769493418372088860044436388950444783626061829630853193089 : Int) * 40082834293750996929664381360713895668162213914881 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP2 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (1017521827000769493418372088860044436388950444783626061829630853193089) (253768454621137877196377021830656786722787693405752127076805106758563470721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253768454621137877196377021830656786722787693405752127076805106758563470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253768454621137877196377021830656786722787693405752127076805106758563470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017521827000769493418372088860044436388950444783626061829630853193089 : Int) * 253768454621137877196377021830656786722787693405752127076805106758563470721 = (1017521827000769493418372088860044436388950444783626061829630853193089 : Int) * 253768454621137877196377021830656786722787693405752127076805106758563470721 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP2 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 2 q11EdgeS004G031082F04LogP2 q11EdgeS004G031082F04LogP3 q11EdgeS004G031082F04LogP2_exact hBridge19
theorem q11EdgeS004G031082F04LogP4_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F04LogP4 := by
  have hBridge1 : q11EdgeS004G031082F04LogP4 = N3.frac (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681) (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP3 = N3.frac (1017521827000769493418372088860044436388950444783626061829630853193089) (253768454621137877196377021830656786722787693405752127076805106758563470721) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (253768454621137877196377021830656786722787693405752127076805106758563470721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1017521827000769493418372088860044436388950444783626061829630853193089 : Int) * (100580682452204617036929 : Int) * (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 : Int) = (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681 : Int) * 253768454621137877196377021830656786722787693405752127076805106758563470721 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP3 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681) (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681 : Int) * 1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 = (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681 : Int) * 1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP3 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 3 q11EdgeS004G031082F04LogP3 q11EdgeS004G031082F04LogP4 q11EdgeS004G031082F04LogP3_exact hBridge19
theorem q11EdgeS004G031082F04LogP5_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F04LogP5 := by
  have hBridge1 : q11EdgeS004G031082F04LogP5 = N3.frac (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649) (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP4 = N3.frac (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681) (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102343039769751478278413667053158259791199676830299231638565261158703835363568476069480583681 : Int) * (100580682452204617036929 : Int) * (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 : Int) = (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649 : Int) * 1606633605020300980822142344760071208263476428769684358626432484588677899882592046625197020313244161 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP4 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649) (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649 : Int) * 10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 = (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649 : Int) * 10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP4 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 4 q11EdgeS004G031082F04LogP4 q11EdgeS004G031082F04LogP5 q11EdgeS004G031082F04LogP4_exact hBridge19
theorem q11EdgeS004G031082F04LogP6_exact : (q11EdgeS004G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F04LogP6 := by
  have hBridge1 : q11EdgeS004G031082F04LogP6 = N3.frac (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921) (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841) := rfl
  have hBridge2 : q11EdgeS004G031082F04LogP5 = N3.frac (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649) (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201) := rfl
  have hBridge3 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hInt4 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge8 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge10 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge9.trans hBridge8
  have hInt11 : (10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10293732784274721761226694046058612042414528913643126189681322373028348673840655893112348902807403427172903651755649 : Int) * (100580682452204617036929 : Int) * (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 : Int) = (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921 : Int) * 10171758915560338957034313021438571830955822485779480012269232049942769457954033011142323675665575703147926469285372229699201 * 6331100559440751524672641 := rfl
  have hBridge15 : (q11EdgeS004G031082F04LogP5 * (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921) (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921 : Int) * 64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 = (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921 : Int) * 64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 := rfl
  have hBridge19 : (q11EdgeS004G031082F04LogP5 * (q11EdgeS004G031082F04LogY ^ 2)) = q11EdgeS004G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04LogY ^ 2) 5 q11EdgeS004G031082F04LogP5 q11EdgeS004G031082F04LogP6 q11EdgeS004G031082F04LogP5_exact hBridge19
def q11EdgeS004G031082F04LogPositive : QI := ⟨((4089269677057 : Rat) / 1099511627776), ((1022317419267 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082F04LogPositive_exact : logPos q11EdgeS004G031082F04LogArgument q11EdgeS004G031082F04LogK = q11EdgeS004G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082F04LogArgument q11EdgeS004G031082F04LogK q11EdgeS004G031082F04LogDown q11EdgeS004G031082F04LogUp q11EdgeS004G031082F04LogY q11EdgeS004G031082F04LogH0 q11EdgeS004G031082F04LogP6 q11EdgeS004G031082F04LogPositive
    q11EdgeS004G031082F04LogDown_exact q11EdgeS004G031082F04LogUp_exact q11EdgeS004G031082F04LogY_exact q11EdgeS004G031082F04LogH0_exact q11EdgeS004G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04LogDown = N3.frac (1416656204353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082F04LogUp = N3.frac (708328102177) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082F04LogY = N3.frac (317144576577) (2516167832129) := rfl
  have hBridge7 : q11EdgeS004G031082F04LogH0 = N3.frac (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316) (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055) := rfl
  have hBridge8 : q11EdgeS004G031082F04LogP6 = N3.frac (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921) (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1416656204353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1416656204352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2516167832129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516167832128 rfl
  have hInt15 : (0 : Int) * 2516167832129 ≤ (317144576577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317144576577 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G031082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317144576577 : Int) * (562437903397382659223287623490252001215500364793242849872663690695991047979993462848885631570452452992533323353142608007335316 : Int) * (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) = (178374130723818553229411837049700569812516752521542041773598704552902175342997517942437813760710366748627977377395038258783848502878493332 : Int) * 2516167832129 * 559446740355818642636887216179121450702570236717871400674807762746852320187471815612827802161606663673135955810695472633456055 := rfl
  have hBridge21 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0) = N3.frac (178374130723818553229411837049700569812516752521542041773598704552902175342997517942437813760710366748627977377395038258783848502878493332) (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (178374130723818553229411837049700569812516752521542041773598704552902175342997517942437813760710366748627977377395038258783848502878493332 : Int) * (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) = (356748261447637106458823674099401139625033505043084083547197409105804350685995035884875627521420733497255954754790076517567697005756986664 : Int) * 1 * 1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) = N3.frac (356748261447637106458823674099401139625033505043084083547197409105804350685995035884875627521420733497255954754790076517567697005756986664) (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (162037254384343706829891063193778241514078727405694804085911674775544974792881428231451170866005571877586818206943397084151423274422690095882543373805669364231489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317144576577 : Int) * (1035350668422983881697853478565478442393921847461493023513950858480488457756245825166694760616244606395326005394858563554750792587117361921 : Int) * (162037254384343706829891063193778241514078727405694804085911674775544974792881428231451170866005571877586818206943397084151423274422690095882543373805669364231489 : Int) = (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 2516167832129 * 64398428560800514019745164950201587044016673795953946988633791425885781572515613659827067014140207890855323274406705149290279262327141964289424259841 := rfl
  have hBridge31 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) = N3.frac (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417) (162037254384343706829891063193778241514078727405694804085911674775544974792881428231451170866005571877586818206943397084151423274422690095882543373805669364231489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2516167832129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (317144576577 : Int) * (317144576577 : Int) * (6331100559440751524672641 : Int) = (100580682452204617036929 : Int) * 2516167832129 * 2516167832129 := rfl
  have hBridge36 : (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) = N3.frac (100580682452204617036929) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G031082F04LogY ^ 2) = (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogY) := pow_two q11EdgeS004G031082F04LogY
  have hBridge38 : (q11EdgeS004G031082F04LogY ^ 2) = N3.frac (100580682452204617036929) (6331100559440751524672641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6331100559440751524672641 - (100580682452204617036929 : Int) * 1) * (6331100559440751524672641 : Int) = (6230519876988546907635712 : Int) * 1 * 6331100559440751524672641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2)) = N3.frac (6230519876988546907635712) (6331100559440751524672641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (162037254384343706829891063193778241514078727405694804085911674775544974792881428231451170866005571877586818206943397084151423274422690095882543373805669364231489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6331100559440751524672641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (159463007225316048213969774593716478873634758949607721647868971966840572750558678260213996061639888203379828012957246952342576202794090027307789806993272574312448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6230519876988546907635712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 6331100559440751524672641 * (159463007225316048213969774593716478873634758949607721647868971966840572750558678260213996061639888203379828012957246952342576202794090027307789806993272574312448 : Int) = (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 162037254384343706829891063193778241514078727405694804085911674775544974792881428231451170866005571877586818206943397084151423274422690095882543373805669364231489 * (6230519876988546907635712 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))) = N3.frac (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417) (159463007225316048213969774593716478873634758949607721647868971966840572750558678260213996061639888203379828012957246952342576202794090027307789806993272574312448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (159463007225316048213969774593716478873634758949607721647868971966840572750558678260213996061639888203379828012957246952342576202794090027307789806993272574312448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * (79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 : Int) = (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 1 * 159463007225316048213969774593716478873634758949607721647868971966840572750558678260213996061639888203379828012957246952342576202794090027307789806993272574312448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2)))) = N3.frac (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417) (79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G031082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G031082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G031082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((708328102177 : Int) * 1099511627776 - (1416656204353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1416656204353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1416656204353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1416656204353 : Int) = (1 : Int) * 1099511627776 * (1416656204353 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) / q11EdgeS004G031082F04LogDown) = N3.frac (1) (1416656204353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((356748261447637106458823674099401139625033505043084083547197409105804350685995035884875627521420733497255954754790076517567697005756986664 : Int) * 79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 - (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095) * (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) = (1111363566997245386128638852830404785048637645158246762987200243510437595331554487051333612338934944949388027492607868097821217201637725874655773174401372419229449 : Int) * 1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 * 79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) = N3.frac (1111363566997245386128638852830404785048637645158246762987200243510437595331554487051333612338934944949388027492607868097821217201637725874655773174401372419229449) (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G031082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1111363566997245386128638852830404785048637645158246762987200243510437595331554487051333612338934944949388027492607868097821217201637725874655773174401372419229449 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) * (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Int) = (311077537021636414703348652486958930155511648126393410026598458621518129383948693783421411194484326132673647800759555513861548562811029161794893455810906974944644292290659436069 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogK : Rat) * L2.lo)) = N3.frac (311077537021636414703348652486958930155511648126393410026598458621518129383948693783421411194484326132673647800759555513861548562811029161794893455810906974944644292290659436069) (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((356748261447637106458823674099401139625033505043084083547197409105804350685995035884875627521420733497255954754790076517567697005756986664 : Int) * 79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 + (328355849345721147495961601309435205982441830551604787254571449665180161551240333699615380298243271283105692252829236831373884071796486131440808324417 : Int) * 1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095) * (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) = (1111363567033364529556668179054960561192675517816315364347876770108440454794724304821970049045892636782194787333749494245632433253088853122553386648859861334915319 : Int) * 1407661891872735732134739874862093795166087696490764838427339796094567968704624741155816546568349539050034914187279968087918168546338591095 * 79731503612658024106984887296858239436817379474803860823934485983420286375279339130106998030819944101689914006478623476171288101397045013653894903496636287156224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) = N3.frac (1111363567033364529556668179054960561192675517816315364347876770108440454794724304821970049045892636782194787333749494245632433253088853122553386648859861334915319) (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1416656204353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1111363567033364529556668179054960561192675517816315364347876770108440454794724304821970049045892636782194787333749494245632433253088853122553386648859861334915319 : Int) * 1416656204353 + (1 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) * (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) = (1111363567036460010792850649794708055095011428400800673554761024289341394824935109531773832596467585803730389150794780576047810600741221602108325584819281151424759 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 * 1416656204353 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) / q11EdgeS004G031082F04LogDown)) = N3.frac (1111363567036460010792850649794708055095011428400800673554761024289341394824935109531773832596467585803730389150794780576047810600741221602108325584819281151424759) (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G031082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1111363567036460010792850649794708055095011428400800673554761024289341394824935109531773832596467585803730389150794780576047810600741221602108325584819281151424759 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320) * (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Int) = (311077537022384374311162257994958049469243692866101164665512291479307643185904157309687142987139020863720739973700046181322778263870086725260005314909381403330381350900842674651 : Int) * 4385232698696191325884168801327203169024955871114212345316396729088115750640363652155884891695096925592945270356324291189420845576837475750964219692314995793592320 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) / q11EdgeS004G031082F04LogDown)) + ((q11EdgeS004G031082F04LogK : Rat) * L2.hi)) = N3.frac (311077537022384374311162257994958049469243692866101164665512291479307643185904157309687142987139020863720739973700046181322778263870086725260005314909381403330381350900842674651) (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4089269677057 : Int) * 83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 ≤ (311077537021636414703348652486958930155511648126393410026598458621518129383948693783421411194484326132673647800759555513861548562811029161794893455810906974944644292290659436069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32215748763804542545088822131332240648175373014828874655531310065294824059430660328960019815854528121129281233013106688476572182690186047759418474842589425010484272680396652544 rfl
  have hInt114 : (311077537021636414703348652486958930155511648126393410026598458621518129383948693783421411194484326132673647800759555513861548562811029161794893455810906974944644292290659436069 : Int) * 1099511627776 < ((4089269677057 : Int)+1) * 83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51425927160423960222172087928161838350866296279799504123239074324355821208825787504213443847153149445264480790079626526653677710056500425151733786744839541389515727319603347455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogK : Rat) * L2.lo))) = N3.frac (4089269677057) 1099511627776 := root129_rdn_cert (4089269677057 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4089269677068 : Int)-1) * 83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 < (311077537022384374311162257994958049469243692866101164665512291479307643185904157309687142987139020863720739973700046181322778263870086725260005314909381403330381350900842674651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18189275419355475372110786952351991906690205630708564939169707740458564997897876066823307207736592438499455162519160519256325969232888501933070491681193095019373175606582706175 rfl
  have hInt118 : (311077537022384374311162257994958049469243692866101164665512291479307643185904157309687142987139020863720739973700046181322778263870086725260005314909381403330381350900842674651 : Int) * 1099511627776 ≤ (4089269677068 : Int) * 83641675924228502767260910059494078999041669294628378778770384389650645268256447833173463663007677566393762023092733215130249892746686472911152261587428966400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65452400504873027395150123107142087092351463663919813839600676649192080270358571766350156455271085127894306860573572695873923923513797970978081769906235871380626824393417293824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) / q11EdgeS004G031082F04LogDown)) + ((q11EdgeS004G031082F04LogK : Rat) * L2.hi))) = N3.frac (4089269677068) 1099511627776 := root129_rup_cert (4089269677068 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G031082F04LogPositive.lo = N3.frac (4089269677057) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G031082F04LogPositive.hi = N3.frac (1022317419267) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4089269677057 : Int) * 1099511627776 = (4089269677057 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogK : Rat) * L2.lo))) = q11EdgeS004G031082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4089269677068 : Int) * 274877906944 = (1022317419267 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G031082F04LogY * q11EdgeS004G031082F04LogP6) / ((1 : Rat) - (q11EdgeS004G031082F04LogY ^ 2))))) + ((q11EdgeS004G031082F04LogUp - q11EdgeS004G031082F04LogDown) / q11EdgeS004G031082F04LogDown)) + ((q11EdgeS004G031082F04LogK : Rat) * L2.hi))) = q11EdgeS004G031082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G031082F04LogValue : QI := ⟨((4089269677057 : Rat) / 1099511627776), ((1022317419267 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082F04LogValue_exact : logI q11EdgeS004G031082F04LogArgument = q11EdgeS004G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082F04LogArgument q11EdgeS004G031082F04LogK q11EdgeS004G031082F04LogPositive q11EdgeS004G031082F04LogValue q11EdgeS004G031082F04LogK_exact q11EdgeS004G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04LogArgument = N3.frac (1681821381125360977614633531866476426729036601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (1681821381125360977614633531866476426729036601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681821381125360977614633531866476426729036600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F04LogPositive.lo = N3.frac (4089269677057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G031082F04LogPositive.hi = N3.frac (1022317419267) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G031082F04LogValue.lo = N3.frac (4089269677057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G031082F04LogValue.hi = N3.frac (1022317419267) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4089269677057 : Int) * 1099511627776 = (4089269677057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G031082F04LogPositive.lo = q11EdgeS004G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1022317419267 : Int) * 274877906944 = (1022317419267 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G031082F04LogPositive.hi = q11EdgeS004G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082F04AtanMagnitude : Rat := ((40564258386933278073301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082F04AtanReduced : Rat := ((6030117962650000000000 : Rat) / 40564258386933278073301)
def q11EdgeS004G031082F04AtanRatio : Rat := ((-16443786536333278073301 : Rat) / 168287151510383112293204)
def q11EdgeS004G031082F04AtanDown : Rat := ((-107436214465 : Rat) / 1099511627776)
def q11EdgeS004G031082F04AtanUp : Rat := ((-1678690851 : Rat) / 17179869184)
def q11EdgeS004G031082F04AtanIndex : Nat := 1
theorem q11EdgeS004G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082F04AtanArgument = q11EdgeS004G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082F04AtanArgument = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (40564258386933278073301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40564258386933278073301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082F04AtanMagnitude = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40564258386933278073301 : Int) * 6030117962650000000000 = (40564258386933278073301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082F04AtanArgument = q11EdgeS004G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082F04AtanMagnitude = q11EdgeS004G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G031082F04AtanMagnitude = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (40564258386933278073301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34534140424283278073300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (40564258386933278073301 : Int) = (6030117962650000000000 : Int) * 1 * (40564258386933278073301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082F04AtanMagnitude) = N3.frac (6030117962650000000000) (40564258386933278073301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082F04AtanReduced = N3.frac (6030117962650000000000) (40564258386933278073301) := rfl
  have hInt14 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 40564258386933278073301 = (6030117962650000000000 : Int) * 40564258386933278073301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082F04AtanMagnitude) = q11EdgeS004G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082F04AtanIndex_exact : atIdx q11EdgeS004G031082F04AtanReduced = q11EdgeS004G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G031082F04AtanReduced = N3.frac (6030117962650000000000) (40564258386933278073301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (40564258386933278073301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40564258386933278073300 rfl
  have hInt12 : (1 : Int) * 40564258386933278073301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7676685314266721926699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40564258386933278073301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40564258386933278073300 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6030117962650000000000 : Int) * 8 < (3 : Int) * 40564258386933278073301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73451831459599834219902 rfl
  have hBridge25 : q11EdgeS004G031082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G031082F04AtanIndex]
theorem q11EdgeS004G031082F04AtanRatio_exact : (q11EdgeS004G031082F04AtanReduced - (q11EdgeS004G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082F04AtanReduced * ((q11EdgeS004G031082F04AtanIndex : Rat) / 4)) = q11EdgeS004G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G031082F04AtanReduced = N3.frac (6030117962650000000000) (40564258386933278073301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G031082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G031082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162257033547733112293204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 4 - (1 : Int) * 40564258386933278073301) * (162257033547733112293204 : Int) = (-16443786536333278073301 : Int) * 40564258386933278073301 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082F04AtanReduced - ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16443786536333278073301) (162257033547733112293204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (40564258386933278073301 : Int) = (1507529490662500000000 : Int) * 40564258386933278073301 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082F04AtanReduced * ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1507529490662500000000) (40564258386933278073301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40564258386933278073301 + (1507529490662500000000 : Int) * 1) * (40564258386933278073301 : Int) = (42071787877595778073301 : Int) * 1 * 40564258386933278073301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082F04AtanReduced * ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42071787877595778073301) (40564258386933278073301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (162257033547733112293204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40564258386933278073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168287151510383112293204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42071787877595778073301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-16443786536333278073301 : Int) * 40564258386933278073301 * (168287151510383112293204 : Int) = (-16443786536333278073301 : Int) * 162257033547733112293204 * (42071787877595778073301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F04AtanReduced - ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F04AtanReduced * ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16443786536333278073301) (168287151510383112293204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082F04AtanRatio = N3.frac (-16443786536333278073301) (168287151510383112293204) := rfl
  have hInt35 : (168287151510383112293204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168287151510383112293204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-16443786536333278073301 : Int) * 168287151510383112293204 = (-16443786536333278073301 : Int) * 168287151510383112293204 := rfl
  have hBridge38 : ((q11EdgeS004G031082F04AtanReduced - ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F04AtanReduced * ((q11EdgeS004G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082F04AtanDown_exact : rdn q11EdgeS004G031082F04AtanRatio = q11EdgeS004G031082F04AtanDown := by
  have hBridge1 : q11EdgeS004G031082F04AtanRatio = N3.frac (-16443786536333278073301) (168287151510383112293204) := rfl
  have hInt2 : 0 < (168287151510383112293204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107436214465 : Int) * 168287151510383112293204 ≤ (-16443786536333278073301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8593185833611350387284 rfl
  have hInt4 : (-16443786536333278073301 : Int) * 1099511627776 < ((-107436214465 : Int)+1) * 168287151510383112293204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159693965676771761905919 rfl
  have hBridge5 : (rdn q11EdgeS004G031082F04AtanRatio) = N3.frac (-107436214465) 1099511627776 := root129_rdn_cert (-107436214465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107436214465 : Int) * 1099511627776 = (-107436214465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082F04AtanRatio) = q11EdgeS004G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082F04AtanUp_exact : rup q11EdgeS004G031082F04AtanRatio = q11EdgeS004G031082F04AtanUp := by
  have hBridge1 : q11EdgeS004G031082F04AtanRatio = N3.frac (-16443786536333278073301) (168287151510383112293204) := rfl
  have hInt2 : 0 < (168287151510383112293204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107436214464 : Int)-1) * 168287151510383112293204 < (-16443786536333278073301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8593185833611350387283 rfl
  have hInt4 : (-16443786536333278073301 : Int) * 1099511627776 ≤ (-107436214464 : Int) * 168287151510383112293204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159693965676771761905920 rfl
  have hBridge5 : (rup q11EdgeS004G031082F04AtanRatio) = N3.frac (-107436214464) 1099511627776 := root129_rup_cert (-107436214464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F04AtanUp = N3.frac (-1678690851) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107436214464 : Int) * 17179869184 = (-1678690851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082F04AtanRatio) = q11EdgeS004G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082F04AtanH0 : Rat := ((1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G031082F04AtanH1 : Rat := ((490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G031082F04AtanH2 : Rat := ((1216136168207255301092768547453277558975269285857420477858209516205138285893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G031082F04AtanH3 : Rat := ((143622591837359628403062335101527628040981498772799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G031082F04AtanH4 : Rat := ((13194301154153795644641911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F04AtanP1 : Rat := ((11542540178569475236225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G031082F04AtanP2 : Rat := ((133230233773890653273330509140773519552250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G031082F04AtanP3 : Rat := ((1537815326335336751636782970640724068615762931214353830902278890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G031082F04AtanP4 : Rat := ((17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G031082F04AtanP5 : Rat := ((204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G031082F04AtanP6 : Rat := ((2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G031082F04AtanH6_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 6 0 = q11EdgeS004G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082F04AtanH5_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 5 1 = q11EdgeS004G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11542540178569475236225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH6)) = q11EdgeS004G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 5 0 q11EdgeS004G031082F04AtanH6 q11EdgeS004G031082F04AtanH5 q11EdgeS004G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_406ec65e2705874e : q11EdgeS004G031082F04AtanH4 = N3.frac (13194301154153795644641911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanH4_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 4 2 = q11EdgeS004G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH4 = N3.frac (13194301154153795644641911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_406ec65e2705874e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11542540178569475236225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11542540178569475236225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH5) = N3.frac (-11542540178569475236225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11542540178569475236225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194301154153795644641911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH5)) = N3.frac (13194301154153795644641911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194301154153795644641911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194301154153795644641911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH5)) = q11EdgeS004G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 4 1 q11EdgeS004G031082F04AtanH5 q11EdgeS004G031082F04AtanH4 q11EdgeS004G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_531dabf22f78a05f : q11EdgeS004G031082F04AtanH3 = N3.frac (143622591837359628403062335101527628040981498772799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanH3_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 3 3 = q11EdgeS004G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH3 = N3.frac (143622591837359628403062335101527628040981498772799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_531dabf22f78a05f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH4 = N3.frac (13194301154153795644641911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_406ec65e2705874e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11542540178569475236225 : Int) * (13194301154153795644641911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152295751199965785586066191054912986422260425975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH4) = N3.frac (-152295751199965785586066191054912986422260425975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152295751199965785586066191054912986422260425975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143622591837359628403062335101527628040981498772799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH4)) = N3.frac (143622591837359628403062335101527628040981498772799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143622591837359628403062335101527628040981498772799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143622591837359628403062335101527628040981498772799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH4)) = q11EdgeS004G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 3 2 q11EdgeS004G031082F04AtanH4 q11EdgeS004G031082F04AtanH3 q11EdgeS004G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06fe8384083047b9 : q11EdgeS004G031082F04AtanH2 = N3.frac (1216136168207255301092768547453277558975269285857420477858209516205138285893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanH2_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 2 4 = q11EdgeS004G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH2 = N3.frac (1216136168207255301092768547453277558975269285857420477858209516205138285893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06fe8384083047b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH3 = N3.frac (143622591837359628403062335101527628040981498772799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_531dabf22f78a05f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11542540178569475236225 : Int) * (143622591837359628403062335101527628040981498772799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1657769536833007861691324112312994498635410935476692024012716258129443775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH3) = N3.frac (-1657769536833007861691324112312994498635410935476692024012716258129443775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1657769536833007861691324112312994498635410935476692024012716258129443775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216136168207255301092768547453277558975269285857420477858209516205138285893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH3)) = N3.frac (1216136168207255301092768547453277558975269285857420477858209516205138285893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216136168207255301092768547453277558975269285857420477858209516205138285893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216136168207255301092768547453277558975269285857420477858209516205138285893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH3)) = q11EdgeS004G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 2 3 q11EdgeS004G031082F04AtanH3 q11EdgeS004G031082F04AtanH2 q11EdgeS004G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b68c01274e792fb : q11EdgeS004G031082F04AtanH1 = N3.frac (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanH1_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 1 5 = q11EdgeS004G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH1 = N3.frac (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b68c01274e792fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH2 = N3.frac (1216136168207255301092768547453277558975269285857420477858209516205138285893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_06fe8384083047b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11542540178569475236225 : Int) * (1216136168207255301092768547453277558975269285857420477858209516205138285893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2807460116828753995127672262316568734291603120085315178122996861247441400252493439974341552014785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH2) = N3.frac (-2807460116828753995127672262316568734291603120085315178122996861247441400252493439974341552014785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2807460116828753995127672262316568734291603120085315178122996861247441400252493439974341552014785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH2)) = N3.frac (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH2)) = q11EdgeS004G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 1 4 q11EdgeS004G031082F04AtanH2 q11EdgeS004G031082F04AtanH1 q11EdgeS004G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_50f554949b1fd7e6 : q11EdgeS004G031082F04AtanH0 = N3.frac (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanH0_exact : hsum (-q11EdgeS004G031082F04AtanDown ^ 2) 0 6 = q11EdgeS004G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge8 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (-11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F04AtanH0 = N3.frac (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50f554949b1fd7e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F04AtanH1 = N3.frac (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0b68c01274e792fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11542540178569475236225 : Int) * (490605545180901475038122341862849969738933141544301474679643614545685315255075473615329900530334271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5662834217079537262622179990487182802810516650199673790794858543210523871468521963586721995063420580673658099755938166975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH1) = N3.frac (-5662834217079537262622179990487182802810516650199673790794858543210523871468521963586721995063420580673658099755938166975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5662834217079537262622179990487182802810516650199673790794858543210523871468521963586721995063420580673658099755938166975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH1)) = N3.frac (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F04AtanDown ^ 2)) * q11EdgeS004G031082F04AtanH1)) = q11EdgeS004G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F04AtanDown ^ 2) 0 5 q11EdgeS004G031082F04AtanH1 q11EdgeS004G031082F04AtanH0 q11EdgeS004G031082F04AtanH1_exact hBridge33
theorem q11EdgeS004G031082F04AtanP0_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6ab717b26e67ab7 : q11EdgeS004G031082F04AtanP1 = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP1_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP1 = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6ab717b26e67ab7
  have hBridge2 : q11EdgeS004G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP0 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11542540178569475236225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11542540178569475236225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP0 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 0 q11EdgeS004G031082F04AtanP0 q11EdgeS004G031082F04AtanP1 q11EdgeS004G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_546dadc5a8a4854c : q11EdgeS004G031082F04AtanP2 = N3.frac (133230233773890653273330509140773519552250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP2_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP2 = N3.frac (133230233773890653273330509140773519552250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_546dadc5a8a4854c
  have hBridge2 : q11EdgeS004G031082F04AtanP1 = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6ab717b26e67ab7
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11542540178569475236225 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133230233773890653273330509140773519552250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP1 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (133230233773890653273330509140773519552250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133230233773890653273330509140773519552250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133230233773890653273330509140773519552250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP1 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 1 q11EdgeS004G031082F04AtanP1 q11EdgeS004G031082F04AtanP2 q11EdgeS004G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04585be8051ba8df : q11EdgeS004G031082F04AtanP3 = N3.frac (1537815326335336751636782970640724068615762931214353830902278890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP3_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP3 = N3.frac (1537815326335336751636782970640724068615762931214353830902278890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04585be8051ba8df
  have hBridge2 : q11EdgeS004G031082F04AtanP2 = N3.frac (133230233773890653273330509140773519552250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_546dadc5a8a4854c
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133230233773890653273330509140773519552250625 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1537815326335336751636782970640724068615762931214353830902278890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP2 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (1537815326335336751636782970640724068615762931214353830902278890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1537815326335336751636782970640724068615762931214353830902278890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1537815326335336751636782970640724068615762931214353830902278890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP2 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 2 q11EdgeS004G031082F04AtanP2 q11EdgeS004G031082F04AtanP3 q11EdgeS004G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c958f02f859b5970 : q11EdgeS004G031082F04AtanP4 = N3.frac (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP4_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP4 = N3.frac (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c958f02f859b5970
  have hBridge2 : q11EdgeS004G031082F04AtanP3 = N3.frac (1537815326335336751636782970640724068615762931214353830902278890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04585be8051ba8df
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1537815326335336751636782970640724068615762931214353830902278890625 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP3 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP3 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 3 q11EdgeS004G031082F04AtanP3 q11EdgeS004G031082F04AtanP4 q11EdgeS004G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14115bcafd94ff69 : q11EdgeS004G031082F04AtanP5 = N3.frac (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP5_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP5 = N3.frac (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14115bcafd94ff69
  have hBridge2 : q11EdgeS004G031082F04AtanP4 = N3.frac (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c958f02f859b5970
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17750295191445553703162816061490033102613756056244734127509664660764139007379502812890625 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP4 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP4 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 4 q11EdgeS004G031082F04AtanP4 q11EdgeS004G031082F04AtanP5 q11EdgeS004G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b623a5368f6efe4 : q11EdgeS004G031082F04AtanP6 = N3.frac (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanP6_exact : (q11EdgeS004G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G031082F04AtanP6 = N3.frac (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b623a5368f6efe4
  have hBridge2 : q11EdgeS004G031082F04AtanP5 = N3.frac (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14115bcafd94ff69
  have hBridge3 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107436214465 : Int) * (-107436214465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11542540178569475236225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F04AtanDown ^ 2) = (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanDown) := pow_two q11EdgeS004G031082F04AtanDown
  have hBridge10 : (q11EdgeS004G031082F04AtanDown ^ 2) = N3.frac (11542540178569475236225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204883495428728859065425428359706993839722536821289709862772573783852700227914142261690234764625190646962890625 : Int) * (11542540178569475236225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F04AtanP5 * (q11EdgeS004G031082F04AtanDown ^ 2)) = N3.frac (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F04AtanP5 * (q11EdgeS004G031082F04AtanDown ^ 2)) = q11EdgeS004G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F04AtanDown ^ 2) 5 q11EdgeS004G031082F04AtanP5 q11EdgeS004G031082F04AtanP6 q11EdgeS004G031082F04AtanP5_exact hBridge19
def q11EdgeS004G031082F04AtanSeries : QI := ⟨((-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685 : Rat) / (9009 * 2 ^ 520)), ((-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G031082F04AtanShifted : QI := ⟨((2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F04AtanPositive : QI := ⟨((20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G031082F04AtanValue : QI := ⟨((1564848172231 : Rat) / 1099511627776), ((782424086117 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_95a9e8568224e530 : q11EdgeS004G031082F04AtanSeries.lo = N3.frac (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57372de19576f847 : q11EdgeS004G031082F04AtanSeries.hi = N3.frac (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanSeries_exact : atser q11EdgeS004G031082F04AtanRatio = q11EdgeS004G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082F04AtanRatio q11EdgeS004G031082F04AtanDown q11EdgeS004G031082F04AtanUp q11EdgeS004G031082F04AtanH0 q11EdgeS004G031082F04AtanP6 q11EdgeS004G031082F04AtanSeries
    q11EdgeS004G031082F04AtanDown_exact q11EdgeS004G031082F04AtanUp_exact q11EdgeS004G031082F04AtanH0_exact q11EdgeS004G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04AtanDown = N3.frac (-107436214465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082F04AtanUp = N3.frac (-1678690851) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G031082F04AtanH0 = N3.frac (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50f554949b1fd7e6
  have hBridge7 : q11EdgeS004G031082F04AtanP6 = N3.frac (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b623a5368f6efe4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-107436214465 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107436214464 rfl
  have hBridge11 : q11EdgeS004G031082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-107436214465 : Int) * (1783836331297148115368929806207600046107675597780452220600852075539458278186202425914757507828072096604407240077358074742593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-191648622659699196565646905257250606866568124005787742757158634749397620145132475034481161419485670118273294509149785308644721218207745 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) = N3.frac (-191648622659699196565646905257250606866568124005787742757158634749397620145132475034481161419485670118273294509149785308644721218207745) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082F04AtanDown) = N3.frac (107436214465) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107436214465) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107436214465 : Int) * (2364875977911858268188651612172536491247861828220481493313775517509853403803499502742862842464432938363839616431346883967480712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) = N3.frac (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat)) = N3.frac (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-191648622659699196565646905257250606866568124005787742757158634749397620145132475034481161419485670118273294509149785308644721218207745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) - (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat))) = N3.frac (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-191648622659699196565646905257250606866568124005787742757158634749397620145132475034481161419485670118273294509149785308644721218207745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (254073322746065007767799461684536635056743878849382639021222250038054973041743019294203068091088326300667599231781521774739727955868277587890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3011956586949415302836085069964057299542632296233224360730291086131428973758090679244994470816389059131274554874368659520959701456839276315034929653273724727435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) + (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat))) = N3.frac (-3011956586949415302836085069964057299542632296233224360730291086131428973758090679244994470816389059131274554874368659520959701456839276315034929653273724727435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1678690851 : Int) * 1099511627776 - (-107436214465 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G031082F04AtanUp - q11EdgeS004G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3011956586949415302836085069964057299542632296233224360730291086131428973758090679244994470816389059131274554874368659520959701456839276315034929653273724727435 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) + (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F04AtanUp - q11EdgeS004G031082F04AtanDown)) = N3.frac (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082F04AtanSeries.lo = N3.frac (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95a9e8568224e530
  have hBridge53 : q11EdgeS004G031082F04AtanSeries.hi = N3.frac (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57372de19576f847
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) - (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat))) = q11EdgeS004G031082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082F04AtanDown * q11EdgeS004G031082F04AtanH0) + (((-q11EdgeS004G031082F04AtanDown) * q11EdgeS004G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F04AtanUp - q11EdgeS004G031082F04AtanDown)) = q11EdgeS004G031082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2bc0f8edf723a68 : q11EdgeS004G031082F04AtanShifted.lo = N3.frac (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ed1aa3e64fb1692 : q11EdgeS004G031082F04AtanShifted.hi = N3.frac (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanShifted_exact : atanS q11EdgeS004G031082F04AtanReduced = q11EdgeS004G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082F04AtanReduced q11EdgeS004G031082F04AtanRatio q11EdgeS004G031082F04AtanIndex q11EdgeS004G031082F04AtanSeries q11EdgeS004G031082F04AtanShifted
    q11EdgeS004G031082F04AtanIndex_exact q11EdgeS004G031082F04AtanRatio_exact q11EdgeS004G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082F04AtanSeries.lo = N3.frac (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95a9e8568224e530
  have hBridge9 : q11EdgeS004G031082F04AtanSeries.hi = N3.frac (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57372de19576f847
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3011956586949767448461411116064823469596527064009413007746376330469112387796643423437630326641130824583648803294621384813494950646019065577981763086010541133685 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G031082F04AtanSeries.lo) = N3.frac (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3011956586921291470146288295951540490099425660984735240063022361033338828708825705249967202344725221448775555706189778698486949191174185502140221490949356531851 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G031082F04AtanSeries.hi) = N3.frac (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082F04AtanShifted.lo = N3.frac (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bc0f8edf723a68
  have hBridge21 : q11EdgeS004G031082F04AtanShifted.hi = N3.frac (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ed1aa3e64fb1692
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G031082F04AtanSeries.lo) = q11EdgeS004G031082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G031082F04AtanSeries.hi) = q11EdgeS004G031082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4b532adc609fa76a : q11EdgeS004G031082F04AtanPositive.lo = N3.frac (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68ea6dab5ba8674d : q11EdgeS004G031082F04AtanPositive.hi = N3.frac (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F04AtanPositive_exact : atanP q11EdgeS004G031082F04AtanMagnitude = q11EdgeS004G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082F04AtanMagnitude q11EdgeS004G031082F04AtanReduced q11EdgeS004G031082F04AtanShifted q11EdgeS004G031082F04AtanPositive
    q11EdgeS004G031082F04AtanReduced_exact q11EdgeS004G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04AtanMagnitude = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (40564258386933278073301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34534140424283278073300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082F04AtanShifted.lo = N3.frac (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2bc0f8edf723a68
  have hBridge24 : q11EdgeS004G031082F04AtanShifted.hi = N3.frac (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ed1aa3e64fb1692
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2175994626873767699174630040334548165473205124742167874536522414263424644116771353605977855706446247797175511307804598224237537028626659400912508543987125494095052605487223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F04AtanShifted.hi) = N3.frac (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2175994626860189294568303087288989406537575591296999360676900263816168270939694804318436617476868665195415892838971318518809192338222372479459998861832168749928926630415003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F04AtanShifted.lo) = N3.frac (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082F04AtanPositive.lo = N3.frac (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b532adc609fa76a
  have hBridge46 : q11EdgeS004G031082F04AtanPositive.hi = N3.frac (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ea6dab5ba8674d
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F04AtanShifted.hi) = q11EdgeS004G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F04AtanShifted.lo) = q11EdgeS004G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082F04AtanValue_exact : atanI q11EdgeS004G031082F04AtanArgument = q11EdgeS004G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082F04AtanArgument q11EdgeS004G031082F04AtanMagnitude q11EdgeS004G031082F04AtanPositive q11EdgeS004G031082F04AtanValue
    q11EdgeS004G031082F04AtanMagnitude_exact q11EdgeS004G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04AtanArgument = N3.frac (40564258386933278073301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (40564258386933278073301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40564258386933278073301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F04AtanPositive.lo = N3.frac (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b532adc609fa76a
  have hBridge10 : q11EdgeS004G031082F04AtanPositive.hi = N3.frac (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ea6dab5ba8674d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1564848172231 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14618283737144723846921601510702752924072267298374554019585004534661388187085200667499431289492093902887432302028822551847529750625828514282431320320250281672957197164899991552 rfl
  have hInt13 : (20985378351586729230798338587530850291456227689189758683351259912409192510067930299002628091993441103689501314690048496185991678431105436006191263434627818649389867126658789127 : Int) * 1099511627776 < ((1564848172231 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126704256123447206552811478657167457087596798026431324642481432927646498819655864972258841389941372998736766623771788013489381485112238726287032206093910327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G031082F04AtanPositive.lo) = N3.frac (1564848172231) 1099511627776 := root129_rdn_cert (1564848172231 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1564848172234 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 57921582973495101636719682231608514835226155102753007262387799810274118697137053624367710476313697866591721327133893795895255268710320959487776309083686813317128443444330495 rfl
  have hInt17 : (20985378351600307635478390480542749905659229287581726799116681383338453809966144278128114503652542968953619383813291952270850868464772694626948868777337479158599584864362729721 : Int) * 1099511627776 ≤ (1564848172234 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14687066410294675951837693307128311866324637941298232336965098167778760567207719478847322420405721578019577347325460446065123876842230432049230576217260505186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G031082F04AtanPositive.hi) = N3.frac (1564848172234) 1099511627776 := root129_rup_cert (1564848172234 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082F04AtanValue.lo = N3.frac (1564848172231) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082F04AtanValue.hi = N3.frac (782424086117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564848172231 : Int) * 1099511627776 = (1564848172231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082F04AtanPositive.lo) = q11EdgeS004G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564848172234 : Int) * 549755813888 = (782424086117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082F04AtanPositive.hi) = q11EdgeS004G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082F04 : EV := ⟨⟨((3740098116511 : Rat) / 549755813888), ((1870049058265 : Rat) / 274877906944)⟩, ⟨((4089269677057 : Rat) / 2199023255552), ((1022317419267 : Rat) / 549755813888)⟩, ⟨((1564848172231 : Rat) / 1099511627776), ((782424086117 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082F04AtU_exact : edge q11EdgeS004G031082F04U q11EdgeS004G031082Y = q11EdgeS004G031082F04 := by
  refine q11Edge082_exact q11EdgeS004G031082F04U q11EdgeS004G031082Y q11EdgeS004G031082F04LogArgument q11EdgeS004G031082F04AtanArgument q11EdgeS004G031082F04LogValue q11EdgeS004G031082F04AtanValue q11EdgeS004G031082F04
    q11EdgeS004G031082F04LogArgument_exact q11EdgeS004G031082F04AtanArgument_exact q11EdgeS004G031082F04LogValue_exact q11EdgeS004G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F04U = N3.frac (40564258386933278073301) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (40564258386933278073301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40564258386933278073301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082F04LogValue.lo = N3.frac (4089269677057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G031082F04LogValue.hi = N3.frac (1022317419267) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4089269677057 : Int) * (2199023255552 : Int) = (4089269677057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) = N3.frac (4089269677057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1022317419267 : Int) * (549755813888 : Int) = (1022317419267 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) = N3.frac (1022317419267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082F04AtanValue.lo = N3.frac (1564848172231) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082F04AtanValue.hi = N3.frac (782424086117) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4089269677057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1890246421505 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (1890246421505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (216072297793940380092303671296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40564258386933278073301 : Int) * (1890246421505 : Int) * (216072297793940380092303671296000 : Int) = (1179637603952381731219327635888277 : Int) * 6386789826413462245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (1179637603952381731219327635888277) (216072297793940380092303671296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (1564848172231 : Int) * (10972421372348534926562295808 : Int) = (14744092300297146914331484375 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.lo) = N3.frac (14744092300297146914331484375) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (216072297793940380092303671296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2808939871321224941199947726848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1179637603952381731219327635888277 : Int) * 10972421372348534926562295808 + (14744092300297146914331484375 : Int) * 216072297793940380092303671296000) * (2808939871321224941199947726848000 : Int) = (19109776480257032115920119266547601 : Int) * 216072297793940380092303671296000 * 10972421372348534926562295808 := rfl
  have hBridge57 : ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.lo)) = N3.frac (19109776480257032115920119266547601) (2808939871321224941199947726848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1022317419267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (472561605379 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (472561605379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (40564258386933278073301 : Int) * (472561605379 : Int) * (3511174839151531176499934658560000 : Int) = (19169111064337754842878140597886079 : Int) * 6386789826413462245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (19169111064337754842878140597886079) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (782424086117 : Int) * (5486210686174267463281147904 : Int) = (7372046150162706546140703125 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.hi) = N3.frac (7372046150162706546140703125) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3511174839151531176499934658560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((19169111064337754842878140597886079 : Int) * 5486210686174267463281147904 + (7372046150162706546140703125 : Int) * 3511174839151531176499934658560000) * (3511174839151531176499934658560000 : Int) = (23887220600441887032408190597886079 : Int) * 3511174839151531176499934658560000 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.hi)) = N3.frac (23887220600441887032408190597886079) (3511174839151531176499934658560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2808939871321224941199947726848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7480196233022 : Int) * 2808939871321224941199947726848000 ≤ (19109776480257032115920119266547601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601093367477423878090585723109376 rfl
  have hInt80 : (19109776480257032115920119266547601 : Int) * 1099511627776 < ((7480196233022 : Int)+1) * 2808939871321224941199947726848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2207846503843801063109362003738623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.lo))) = N3.frac (7480196233022) 1099511627776 := root129_rdn_cert (7480196233022 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3511174839151531176499934658560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7480196233060 : Int)-1) * 3511174839151531176499934658560000 < (23887220600441887032408190597886079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3435577749426012436432036565090303 rfl
  have hInt84 : (23887220600441887032408190597886079 : Int) * 1099511627776 ≤ (7480196233060 : Int) * 3511174839151531176499934658560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75597089725518740067898093469696 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.hi))) = N3.frac (7480196233060) 1099511627776 := root129_rup_cert (7480196233060 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082F04.g.lo = N3.frac (3740098116511) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7480196233022 : Int) * 549755813888 = (3740098116511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.lo))) = q11EdgeS004G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082F04.g.hi = N3.frac (1870049058265) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7480196233060 : Int) * 274877906944 = (1870049058265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F04AtanValue.hi))) = q11EdgeS004G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082F04.l.lo = N3.frac (4089269677057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4089269677057 : Int) * 2199023255552 = (4089269677057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.lo) = q11EdgeS004G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082F04.l.hi = N3.frac (1022317419267) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1022317419267 : Int) * 549755813888 = (1022317419267 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F04LogValue.hi) = q11EdgeS004G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082F04.a.lo = N3.frac (1564848172231) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1564848172231 : Int) * 1099511627776 = (1564848172231 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082F04AtanValue.lo = q11EdgeS004G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082F04.a.hi = N3.frac (782424086117) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (782424086117 : Int) * 549755813888 = (782424086117 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082F04AtanValue.hi = q11EdgeS004G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082F04_exact : edge (q11EdgeS004G031082X + frequencyEdge 4) q11EdgeS004G031082Y = q11EdgeS004G031082F04 := by
  rw [q11EdgeS004G031082F04U_exact]
  exact q11EdgeS004G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
