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
def q11EdgeS004G031082F00U : Rat := ((15017099081279429093301 : Rat) / 6386789826413462245000)
def q11EdgeS004G031082F00LogArgument : Rat := ((261875587460437660116530801330945018963076601 : Rat) / 40791084286778503195773189768040440025000000)
def q11EdgeS004G031082F00AtanArgument : Rat := ((15017099081279429093301 : Rat) / 6030117962650000000000)
theorem q11EdgeS004G031082F00U_exact : q11EdgeS004G031082X + frequencyEdge 0 = q11EdgeS004G031082F00U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 2 + (1 : Int) * 6386789826413462245000) * (6386789826413462245000 : Int) = (15017099081279429093301 : Int) * 6386789826413462245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G031082X + frequencyEdge 0) = N3.frac (15017099081279429093301) (6386789826413462245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082F00U = N3.frac (15017099081279429093301) (6386789826413462245000) := rfl
  have hInt9 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15017099081279429093301 : Int) * 6386789826413462245000 = (15017099081279429093301 : Int) * 6386789826413462245000 := rfl
  have hBridge12 : (q11EdgeS004G031082X + frequencyEdge 0) = q11EdgeS004G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082F00LogArgument_exact : q11EdgeS004G031082F00U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082F00LogArgument := by
  have hBridge1 : q11EdgeS004G031082F00U = N3.frac (15017099081279429093301) (6386789826413462245000) := rfl
  have hInt2 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15017099081279429093301 : Int) * (15017099081279429093301 : Int) * (40791084286778503195773189768040440025000000 : Int) = (225513264816963473321508301330945018963076601 : Int) * 6386789826413462245000 * 6386789826413462245000 := rfl
  have hBridge6 : (q11EdgeS004G031082F00U * q11EdgeS004G031082F00U) = N3.frac (225513264816963473321508301330945018963076601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00U ^ 2) = (q11EdgeS004G031082F00U * q11EdgeS004G031082F00U) := pow_two q11EdgeS004G031082F00U
  have hBridge8 : (q11EdgeS004G031082F00U ^ 2) = N3.frac (225513264816963473321508301330945018963076601) (40791084286778503195773189768040440025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((225513264816963473321508301330945018963076601 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 40791084286778503195773189768040440025000000) * (40791084286778503195773189768040440025000000 : Int) = (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082F00U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082F00LogArgument = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := rfl
  have hInt23 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 = (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 := rfl
  have hBridge26 : ((q11EdgeS004G031082F00U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082F00AtanArgument_exact : q11EdgeS004G031082F00U / q11EdgeS004G031082Y = q11EdgeS004G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G031082F00U = N3.frac (15017099081279429093301) (6386789826413462245000) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15017099081279429093301 : Int) * 1277357965282692449 * (6030117962650000000000 : Int) = (15017099081279429093301 : Int) * 6386789826413462245000 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082F00U / q11EdgeS004G031082Y) = N3.frac (15017099081279429093301) (6030117962650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082F00AtanArgument = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hInt10 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15017099081279429093301 : Int) * 6030117962650000000000 = (15017099081279429093301 : Int) * 6030117962650000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082F00U / q11EdgeS004G031082Y) = q11EdgeS004G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082F00LogK : Int := 3
def q11EdgeS004G031082F00LogDown : Rat := ((441173694077 : Rat) / 549755813888)
def q11EdgeS004G031082F00LogUp : Rat := ((882347388155 : Rat) / 1099511627776)
def q11EdgeS004G031082F00LogY : Rat := ((-108582119811 : Rat) / 990929507965)
theorem q11EdgeS004G031082F00LogK_exact : logRed q11EdgeS004G031082F00LogArgument = q11EdgeS004G031082F00LogK := by
  have hBridge1 : q11EdgeS004G031082F00LogArgument = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := rfl
  have hInt2 : (40791084286778503195773189768040440025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17804993617142165745245216070617528641516599 : Int) * 261875587460437660116530801330945018963076601 + (114306673743648261834940494747837423080091826 : Int) * 40791084286778503195773189768040440025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082F00LogArgument.num = (261875587460437660116530801330945018963076601 : Int) ∧ q11EdgeS004G031082F00LogArgument.den = (40791084286778503195773189768040440025000000 : Nat) := N3.canonical hInt2 (-17804993617142165745245216070617528641516599) (114306673743648261834940494747837423080091826) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 261875587460437660116530801330945018963076601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (261875587460437660116530801330945018963076601 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 261875587460437660116530801330945018963076601 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 40791084286778503195773189768040440025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40791084286778503195773189768040440025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40791084286778503195773189768040440025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326328674294228025566185518144323520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261875587460437660116530801330945018963076601 : Int) * 1 * (326328674294228025566185518144323520200000000 : Int) = (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082F00LogArgument / pow2z (3 : Int)) = N3.frac (261875587460437660116530801330945018963076601) (326328674294228025566185518144323520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (326328674294228025566185518144323520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326328674294228025566185518144323520199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (261875587460437660116530801330945018963076601 : Int) * 3 ≤ (4 : Int) * 326328674294228025566185518144323520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519687934795599121915149668584459023910770197 rfl
  have hBridge42 : (q11EdgeS004G031082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (326328674294228025566185518144323520200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326328674294228025566185518144323520199999999 rfl
  have hInt45 : (2 : Int) * 326328674294228025566185518144323520200000000 ≤ (261875587460437660116530801330945018963076601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132969413792856929217221367704188016489229803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 261875587460437660116530801330945018963076601 : Int) - (Nat.log2 40791084286778503195773189768040440025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G031082F00LogDown_exact : rdn (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK) = q11EdgeS004G031082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogArgument = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326328674294228025566185518144323520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261875587460437660116530801330945018963076601 : Int) * 1 * (326328674294228025566185518144323520200000000 : Int) = (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK) = N3.frac (261875587460437660116530801330945018963076601) (326328674294228025566185518144323520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (326328674294228025566185518144323520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (882347388154 : Int) * 326328674294228025566185518144323520200000000 ≤ (261875587460437660116530801330945018963076601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152608000067286222165990210790481495687269376 rfl
  have hInt18 : (261875587460437660116530801330945018963076601 : Int) * 1099511627776 < ((882347388154 : Int)+1) * 326328674294228025566185518144323520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173720674226941803400195307353842024512730623 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK)) = N3.frac (882347388154) 1099511627776 := root129_rdn_cert (882347388154 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F00LogDown = N3.frac (441173694077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882347388154 : Int) * 549755813888 = (441173694077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK)) = q11EdgeS004G031082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F00LogUp_exact : rup (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK) = q11EdgeS004G031082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogArgument = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := rfl
  have hInt10 : (40791084286778503195773189768040440025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (326328674294228025566185518144323520200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261875587460437660116530801330945018963076601 : Int) * 1 * (326328674294228025566185518144323520200000000 : Int) = (261875587460437660116530801330945018963076601 : Int) * 40791084286778503195773189768040440025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK) = N3.frac (261875587460437660116530801330945018963076601) (326328674294228025566185518144323520200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (326328674294228025566185518144323520200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((882347388155 : Int)-1) * 326328674294228025566185518144323520200000000 < (261875587460437660116530801330945018963076601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152608000067286222165990210790481495687269375 rfl
  have hInt18 : (261875587460437660116530801330945018963076601 : Int) * 1099511627776 ≤ (882347388155 : Int) * 326328674294228025566185518144323520200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173720674226941803400195307353842024512730624 rfl
  have hBridge19 : (rup (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK)) = N3.frac (882347388155) 1099511627776 := root129_rup_cert (882347388155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082F00LogUp = N3.frac (882347388155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (882347388155 : Int) * 1099511627776 = (882347388155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082F00LogArgument / pow2z q11EdgeS004G031082F00LogK)) = q11EdgeS004G031082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082F00LogY_exact : logCoordinate q11EdgeS004G031082F00LogDown = q11EdgeS004G031082F00LogY := by
  have hBridge1 : q11EdgeS004G031082F00LogDown = N3.frac (441173694077) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((441173694077 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-108582119811 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082F00LogDown - (1 : Rat)) = N3.frac (-108582119811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((441173694077 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (990929507965 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082F00LogDown + (1 : Rat)) = N3.frac (990929507965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108582119811 : Int) * 549755813888 * (990929507965 : Int) = (-108582119811 : Int) * 549755813888 * (990929507965 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082F00LogDown - (1 : Rat)) / (q11EdgeS004G031082F00LogDown + (1 : Rat))) = N3.frac (-108582119811) (990929507965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082F00LogDown = ((q11EdgeS004G031082F00LogDown - (1 : Rat)) / (q11EdgeS004G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082F00LogDown = N3.frac (-108582119811) (990929507965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt23 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108582119811 : Int) * 990929507965 = (-108582119811 : Int) * 990929507965 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082F00LogDown = q11EdgeS004G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082F00LogH0 : Rat := ((6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012 : Rat) / 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375)
def q11EdgeS004G031082F00LogH1 : Rat := ((6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391 : Rat) / 19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125)
def q11EdgeS004G031082F00LogH2 : Rat := ((1336990164221724748323330463353760783128412470505379886453119977645065632 : Rat) / 6627574317431449161684277194633330605570212678889240603743453837392859375)
def q11EdgeS004G031082F00LogH3 : Rat := ((973301615071193981632881572813226049609194426517 : Rat) / 6749460875690396668080245026196578369558456504375)
def q11EdgeS004G031082F00LogH4 : Rat := ((991587716181561837357724 : Rat) / 8837471607801812985971025)
def q11EdgeS004G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F00LogP1 : Rat := ((11790076742650358675721 : Rat) / 981941289755756998441225)
def q11EdgeS004G031082F00LogP2 : Rat := ((139005909597584891957575130769049572834869841 : Rat) / 964208696527199524011463575170939767079779500625)
def q11EdgeS004G031082F00LogP3 : Rat := ((1638890341837443913322867754351185367486756399454024707604161830361 : Rat) / 946796331061635594526325313519047229367173239841320086249064833913265625)
def q11EdgeS004G031082F00LogP4 : Rat := ((19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281 : Rat) / 929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625)
def q11EdgeS004G031082F00LogP5 : Rat := ((227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601 : Rat) / 912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625)
def q11EdgeS004G031082F00LogP6 : Rat := ((2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321 : Rat) / 896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625)
theorem q11EdgeS004G031082F00LogH6_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 6 0 = q11EdgeS004G031082F00LogH6 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082F00LogH5_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 5 1 = q11EdgeS004G031082F00LogH5 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 981941289755756998441225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH6)) = q11EdgeS004G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 5 0 q11EdgeS004G031082F00LogH6 q11EdgeS004G031082F00LogH5 q11EdgeS004G031082F00LogH6_exact hBridge32
theorem q11EdgeS004G031082F00LogH4_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 4 2 = q11EdgeS004G031082F00LogH4 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH4 = N3.frac (991587716181561837357724) (8837471607801812985971025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (1 : Int) * (981941289755756998441225 : Int) = (1071825158422759879611 : Int) * 981941289755756998441225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH5) = N3.frac (1071825158422759879611) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8837471607801812985971025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 981941289755756998441225 + (1071825158422759879611 : Int) * 9) * (8837471607801812985971025 : Int) = (991587716181561837357724 : Int) * 9 * 981941289755756998441225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH5)) = N3.frac (991587716181561837357724) (8837471607801812985971025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8837471607801812985971025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8837471607801812985971025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (991587716181561837357724 : Int) * 8837471607801812985971025 = (991587716181561837357724 : Int) * 8837471607801812985971025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH5)) = q11EdgeS004G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 4 1 q11EdgeS004G031082F00LogH5 q11EdgeS004G031082F00LogH4 q11EdgeS004G031082F00LogH5_exact hBridge32
theorem q11EdgeS004G031082F00LogH3_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 3 3 = q11EdgeS004G031082F00LogH3 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH3 = N3.frac (973301615071193981632881572813226049609194426517) (6749460875690396668080245026196578369558456504375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH4 = N3.frac (991587716181561837357724) (8837471607801812985971025) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8837471607801812985971025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (991587716181561837357724 : Int) * (964208696527199524011463575170939767079779500625 : Int) = (1298988363427779660202571091755183218487846556 : Int) * 981941289755756998441225 * 8837471607801812985971025 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH4) = N3.frac (1298988363427779660202571091755183218487846556) (964208696527199524011463575170939767079779500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6749460875690396668080245026196578369558456504375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 964208696527199524011463575170939767079779500625 + (1298988363427779660202571091755183218487846556 : Int) * 7) * (6749460875690396668080245026196578369558456504375 : Int) = (973301615071193981632881572813226049609194426517 : Int) * 7 * 964208696527199524011463575170939767079779500625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH4)) = N3.frac (973301615071193981632881572813226049609194426517) (6749460875690396668080245026196578369558456504375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6749460875690396668080245026196578369558456504375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6749460875690396668080245026196578369558456504375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (973301615071193981632881572813226049609194426517 : Int) * 6749460875690396668080245026196578369558456504375 = (973301615071193981632881572813226049609194426517 : Int) * 6749460875690396668080245026196578369558456504375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH4)) = q11EdgeS004G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 3 2 q11EdgeS004G031082F00LogH4 q11EdgeS004G031082F00LogH3 q11EdgeS004G031082F00LogH4_exact hBridge32
theorem q11EdgeS004G031082F00LogH2_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 2 4 = q11EdgeS004G031082F00LogH2 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH2 = N3.frac (1336990164221724748323330463353760783128412470505379886453119977645065632) (6627574317431449161684277194633330605570212678889240603743453837392859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH3 = N3.frac (973301615071193981632881572813226049609194426517) (6749460875690396668080245026196578369558456504375) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6749460875690396668080245026196578369558456504375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (973301615071193981632881572813226049609194426517 : Int) * (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) = (11475300735434915986475024427094662014369934727531765704429210166493757 : Int) * 981941289755756998441225 * 6749460875690396668080245026196578369558456504375 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH3) = N3.frac (11475300735434915986475024427094662014369934727531765704429210166493757) (6627574317431449161684277194633330605570212678889240603743453837392859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6627574317431449161684277194633330605570212678889240603743453837392859375 + (11475300735434915986475024427094662014369934727531765704429210166493757 : Int) * 5) * (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) = (1336990164221724748323330463353760783128412470505379886453119977645065632 : Int) * 5 * 6627574317431449161684277194633330605570212678889240603743453837392859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH3)) = N3.frac (1336990164221724748323330463353760783128412470505379886453119977645065632) (6627574317431449161684277194633330605570212678889240603743453837392859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1336990164221724748323330463353760783128412470505379886453119977645065632 : Int) * 6627574317431449161684277194633330605570212678889240603743453837392859375 = (1336990164221724748323330463353760783128412470505379886453119977645065632 : Int) * 6627574317431449161684277194633330605570212678889240603743453837392859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH3)) = q11EdgeS004G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 2 3 q11EdgeS004G031082F00LogH3 q11EdgeS004G031082F00LogH2 q11EdgeS004G031082F00LogH3_exact hBridge32
theorem q11EdgeS004G031082F00LogH1_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 1 5 = q11EdgeS004G031082F00LogH1 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH1 = N3.frac (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391) (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH2 = N3.frac (1336990164221724748323330463353760783128412470505379886453119977645065632) (6627574317431449161684277194633330605570212678889240603743453837392859375) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6627574317431449161684277194633330605570212678889240603743453837392859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (1336990164221724748323330463353760783128412470505379886453119977645065632 : Int) * (6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375 : Int) = (15763216640342840638987945213905391542669011051148658598952471556328328695316704952597649920672 : Int) * 981941289755756998441225 * 6627574317431449161684277194633330605570212678889240603743453837392859375 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH2) = N3.frac (15763216640342840638987945213905391542669011051148658598952471556328328695316704952597649920672) (6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375 + (15763216640342840638987945213905391542669011051148658598952471556328328695316704952597649920672 : Int) * 3) * (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 : Int) = (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391 : Int) * 3 * 6507888873210768032050371126964373649976858072322001315532572828829306153769547342289820627734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH2)) = N3.frac (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391) (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391 : Int) * 19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 = (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391 : Int) * 19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH2)) = q11EdgeS004G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 1 4 q11EdgeS004G031082F00LogH2 q11EdgeS004G031082F00LogH1 q11EdgeS004G031082F00LogH2_exact hBridge32
theorem q11EdgeS004G031082F00LogH0_exact : hsum (q11EdgeS004G031082F00LogY ^ 2) 0 6 = q11EdgeS004G031082F00LogH0 := by
  have hBridge1 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt2 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge6 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge8 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082F00LogH0 = N3.frac (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012) (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082F00LogH1 = N3.frac (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391) (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125) := rfl
  have hInt19 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11790076742650358675721 : Int) * (6555178523131796553967334962606089824604865105475447291329430243498291139855497457147613577496391 : Int) * (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) = (25762019283165773591674919847577095541202933017804480397880289553483247941156655002133049810125273010104704685805607637 : Int) * 981941289755756998441225 * 19523666619632304096151113380893120949930574216966003946597718486487918461308642026869461883203125 := rfl
  have hBridge23 : ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH1) = N3.frac (25762019283165773591674919847577095541202933017804480397880289553483247941156655002133049810125273010104704685805607637) (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 + (25762019283165773591674919847577095541202933017804480397880289553483247941156655002133049810125273010104704685805607637 : Int) * 1) * (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) = (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012 : Int) * 1 * 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH1)) = N3.frac (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012) (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012 : Int) * 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 = (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012 : Int) * 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082F00LogY ^ 2) * q11EdgeS004G031082F00LogH1)) = q11EdgeS004G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 0 5 q11EdgeS004G031082F00LogH1 q11EdgeS004G031082F00LogH0 q11EdgeS004G031082F00LogH1_exact hBridge32
theorem q11EdgeS004G031082F00LogP0_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F00LogP0 := by
  have hBridge1 : q11EdgeS004G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082F00LogP1_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F00LogP1 := by
  have hBridge1 : q11EdgeS004G031082F00LogP1 = N3.frac (11790076742650358675721) (981941289755756998441225) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11790076742650358675721 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 1 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP0 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11790076742650358675721 : Int) * 981941289755756998441225 = (11790076742650358675721 : Int) * 981941289755756998441225 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP0 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 0 q11EdgeS004G031082F00LogP0 q11EdgeS004G031082F00LogP1 q11EdgeS004G031082F00LogP0_exact hBridge19
theorem q11EdgeS004G031082F00LogP2_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F00LogP2 := by
  have hBridge1 : q11EdgeS004G031082F00LogP2 = N3.frac (139005909597584891957575130769049572834869841) (964208696527199524011463575170939767079779500625) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP1 = N3.frac (11790076742650358675721) (981941289755756998441225) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11790076742650358675721 : Int) * (11790076742650358675721 : Int) * (964208696527199524011463575170939767079779500625 : Int) = (139005909597584891957575130769049572834869841 : Int) * 981941289755756998441225 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP1 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (139005909597584891957575130769049572834869841) (964208696527199524011463575170939767079779500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139005909597584891957575130769049572834869841 : Int) * 964208696527199524011463575170939767079779500625 = (139005909597584891957575130769049572834869841 : Int) * 964208696527199524011463575170939767079779500625 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP1 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 1 q11EdgeS004G031082F00LogP1 q11EdgeS004G031082F00LogP2 q11EdgeS004G031082F00LogP1_exact hBridge19
theorem q11EdgeS004G031082F00LogP3_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F00LogP3 := by
  have hBridge1 : q11EdgeS004G031082F00LogP3 = N3.frac (1638890341837443913322867754351185367486756399454024707604161830361) (946796331061635594526325313519047229367173239841320086249064833913265625) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP2 = N3.frac (139005909597584891957575130769049572834869841) (964208696527199524011463575170939767079779500625) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (964208696527199524011463575170939767079779500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (946796331061635594526325313519047229367173239841320086249064833913265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139005909597584891957575130769049572834869841 : Int) * (11790076742650358675721 : Int) * (946796331061635594526325313519047229367173239841320086249064833913265625 : Int) = (1638890341837443913322867754351185367486756399454024707604161830361 : Int) * 964208696527199524011463575170939767079779500625 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP2 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (1638890341837443913322867754351185367486756399454024707604161830361) (946796331061635594526325313519047229367173239841320086249064833913265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (946796331061635594526325313519047229367173239841320086249064833913265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946796331061635594526325313519047229367173239841320086249064833913265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1638890341837443913322867754351185367486756399454024707604161830361 : Int) * 946796331061635594526325313519047229367173239841320086249064833913265625 = (1638890341837443913322867754351185367486756399454024707604161830361 : Int) * 946796331061635594526325313519047229367173239841320086249064833913265625 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP2 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 2 q11EdgeS004G031082F00LogP2 q11EdgeS004G031082F00LogP3 q11EdgeS004G031082F00LogP2_exact hBridge19
theorem q11EdgeS004G031082F00LogP4_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F00LogP4 := by
  have hBridge1 : q11EdgeS004G031082F00LogP4 = N3.frac (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281) (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP3 = N3.frac (1638890341837443913322867754351185367486756399454024707604161830361) (946796331061635594526325313519047229367173239841320086249064833913265625) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (946796331061635594526325313519047229367173239841320086249064833913265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1638890341837443913322867754351185367486756399454024707604161830361 : Int) * (11790076742650358675721 : Int) * (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 : Int) = (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281 : Int) * 946796331061635594526325313519047229367173239841320086249064833913265625 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP3 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281) (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281 : Int) * 929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 = (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281 : Int) * 929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP3 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 3 q11EdgeS004G031082F00LogP3 q11EdgeS004G031082F00LogP4 q11EdgeS004G031082F00LogP3_exact hBridge19
theorem q11EdgeS004G031082F00LogP5_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F00LogP5 := by
  have hBridge1 : q11EdgeS004G031082F00LogP5 = N3.frac (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601) (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP4 = N3.frac (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281) (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19322642903051943579566744072637952082762179669387837825371820534804432490523755411365281 : Int) * (11790076742650358675721 : Int) * (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 : Int) = (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601 : Int) * 929698410458681147435767303852053378568122581760285902218938975547043736252792477469974375390625 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP4 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601) (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601 : Int) * 912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 = (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601 : Int) * 912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP4 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 4 q11EdgeS004G031082F00LogP4 q11EdgeS004G031082F00LogP5 q11EdgeS004G031082F00LogP4_exact hBridge19
theorem q11EdgeS004G031082F00LogP6_exact : (q11EdgeS004G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F00LogP6 := by
  have hBridge1 : q11EdgeS004G031082F00LogP6 = N3.frac (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321) (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625) := rfl
  have hBridge2 : q11EdgeS004G031082F00LogP5 = N3.frac (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601) (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625) := rfl
  have hBridge3 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hInt4 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge8 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge10 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge9.trans hBridge8
  have hInt11 : (912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227815442697810729265204736743157313507497378384905461084150702600448070682479548778292417435421733743757042601 : Int) * (11790076742650358675721 : Int) * (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 : Int) = (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321 : Int) * 912909256249674527296907239228422444511115388408227140679276013080892612626623606547228681385869020969458271125478515625 * 981941289755756998441225 := rfl
  have hBridge15 : (q11EdgeS004G031082F00LogP5 * (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321) (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321 : Int) * 896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 = (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321 : Int) * 896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 := rfl
  have hBridge19 : (q11EdgeS004G031082F00LogP5 * (q11EdgeS004G031082F00LogY ^ 2)) = q11EdgeS004G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00LogY ^ 2) 5 q11EdgeS004G031082F00LogP5 q11EdgeS004G031082F00LogP6 q11EdgeS004G031082F00LogP5_exact hBridge19
def q11EdgeS004G031082F00LogPositive : QI := ⟨((63888703639 : Rat) / 34359738368), ((511109629113 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082F00LogPositive_exact : logPos q11EdgeS004G031082F00LogArgument q11EdgeS004G031082F00LogK = q11EdgeS004G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082F00LogArgument q11EdgeS004G031082F00LogK q11EdgeS004G031082F00LogDown q11EdgeS004G031082F00LogUp q11EdgeS004G031082F00LogY q11EdgeS004G031082F00LogH0 q11EdgeS004G031082F00LogP6 q11EdgeS004G031082F00LogPositive
    q11EdgeS004G031082F00LogDown_exact q11EdgeS004G031082F00LogUp_exact q11EdgeS004G031082F00LogY_exact q11EdgeS004G031082F00LogH0_exact q11EdgeS004G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00LogDown = N3.frac (441173694077) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082F00LogUp = N3.frac (882347388155) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082F00LogY = N3.frac (-108582119811) (990929507965) := rfl
  have hBridge7 : q11EdgeS004G031082F00LogH0 = N3.frac (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012) (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375) := rfl
  have hBridge8 : q11EdgeS004G031082F00LogP6 = N3.frac (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321) (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (441173694077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 441173694076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (990929507965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990929507964 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108582119811 : Int) * 1 < (0 : Int) * 990929507965 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108582119810 rfl
  have hBridge16 : q11EdgeS004G031082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082F00LogY) = N3.frac (108582119811) (990929507965) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108582119811) (990929507965))
  have hInt18 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108582119811 : Int) * (6416126813030887464670025594446534207119010651875394465152812381119731536327521900832733819511208419796312602564155217012 : Int) * (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) = (-696676650335089418732458748676630073511106303737719293658108938390346884013670081972946364260837682095715199227630327587597689424732 : Int) * 990929507965 * 6390364793747721691078350674598957111577807718857589984754932091566248288386365245830600769701083146786207897878349609375 := rfl
  have hBridge22 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0) = N3.frac (-696676650335089418732458748676630073511106303737719293658108938390346884013670081972946364260837682095715199227630327587597689424732) (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-696676650335089418732458748676630073511106303737719293658108938390346884013670081972946364260837682095715199227630327587597689424732 : Int) * (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) = (-1393353300670178837464917497353260147022212607475438587316217876780693768027340163945892728521675364191430398455260655175195378849464 : Int) * 1 * 6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) = N3.frac (-1393353300670178837464917497353260147022212607475438587316217876780693768027340163945892728521675364191430398455260655175195378849464) (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (888292292177057746852414849006949879390783423380434536931326750361501480626747701035193802897082074437437401360310868564502373185541041879300818350830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108582119811 : Int) * (2685961552568053763049490662014555681624163504442959421208317669038970868817493313171886749300436950008583105463484975719153741390321 : Int) * (888292292177057746852414849006949879390783423380434536931326750361501480626747701035193802897082074437437401360310868564502373185541041879300818350830078125 : Int) = (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 990929507965 * 896423292511774270516855926017130813710093898889413053377815253463745893918802150881505365544059227098401710234220745823930090584585351806640625 := rfl
  have hBridge32 : ((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) = N3.frac (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331) (888292292177057746852414849006949879390783423380434536931326750361501480626747701035193802897082074437437401360310868564502373185541041879300818350830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (990929507965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108582119811 : Int) * (-108582119811 : Int) * (981941289755756998441225 : Int) = (11790076742650358675721 : Int) * 990929507965 * 990929507965 := rfl
  have hBridge37 : (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) = N3.frac (11790076742650358675721) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082F00LogY ^ 2) = (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogY) := pow_two q11EdgeS004G031082F00LogY
  have hBridge39 : (q11EdgeS004G031082F00LogY ^ 2) = N3.frac (11790076742650358675721) (981941289755756998441225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 981941289755756998441225 - (11790076742650358675721 : Int) * 1) * (981941289755756998441225 : Int) = (970151213013106639765504 : Int) * 1 * 981941289755756998441225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2)) = N3.frac (970151213013106639765504) (981941289755756998441225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (888292292177057746852414849006949879390783423380434536931326750361501480626747701035193802897082074437437401360310868564502373185541041879300818350830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (981941289755756998441225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (877626650143329524557354579913621013304766661563601774945251741709957583196440296541673105479852323780327497429769258980074519513753236027316633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (970151213013106639765504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 981941289755756998441225 * (877626650143329524557354579913621013304766661563601774945251741709957583196440296541673105479852323780327497429769258980074519513753236027316633600000000000 : Int) = (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 888292292177057746852414849006949879390783423380434536931326750361501480626747701035193802897082074437437401360310868564502373185541041879300818350830078125 * (970151213013106639765504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))) = N3.frac (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331) (877626650143329524557354579913621013304766661563601774945251741709957583196440296541673105479852323780327497429769258980074519513753236027316633600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (877626650143329524557354579913621013304766661563601774945251741709957583196440296541673105479852323780327497429769258980074519513753236027316633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * (438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 : Int) = (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 1 * 877626650143329524557354579913621013304766661563601774945251741709957583196440296541673105479852323780327497429769258980074519513753236027316633600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2)))) = N3.frac (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331) (438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G031082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G031082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((882347388155 : Int) * 549755813888 - (441173694077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (882347388154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441173694077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (882347388154 : Int) = (1 : Int) * 1099511627776 * (441173694077 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) / q11EdgeS004G031082F00LogDown) = N3.frac (1) (882347388154) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1393353300670178837464917497353260147022212607475438587316217876780693768027340163945892728521675364191430398455260655175195378849464 : Int) * 438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 - (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875) * (614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000 : Int) = (-135176339480507295545900114800453395953249020188327937410332540924422311962390049107142410632175298386952072230911840140086753114065056224820534170580458049 : Int) * 6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 * 438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) = N3.frac (-135176339480507295545900114800453395953249020188327937410332540924422311962390049107142410632175298386952072230911840140086753114065056224820534170580458049) (614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-135176339480507295545900114800453395953249020188327937410332540924422311962390049107142410632175298386952072230911840140086753114065056224820534170580458049 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000) * (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Int) = (55776610380607485668757033459135476968331480129580411564469960585300336772531419305125447200524291629928349853907717325050982446011661552187263181641168735757027299 : Int) * 614338655100330667190148205939534709313336663094521242461676219196970308237508207579171173835896626646229248200838481286052163659627265219121643520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogK : Rat) * L2.lo)) = N3.frac (55776610380607485668757033459135476968331480129580411564469960585300336772531419305125447200524291629928349853907717325050982446011661552187263181641168735757027299) (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1393353300670178837464917497353260147022212607475438587316217876780693768027340163945892728521675364191430398455260655175195378849464 : Int) * 438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 + (291647399108683988430529199785390191648045692712079050689052763529337780106079822823521151449463365340483388235786574319135577435172744537749331 : Int) * 6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875) * (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) = (-675881697398453414141978998164239570969249638258567047353693597912464821122539516614226935641347195814467874039792433265132753529857383040010252429373799611 : Int) * 6332401040785288563680027764244070394277934607660930695498916708602730742611724336865693488460244602772410863292789945844218701171875 * 438813325071664762278677289956810506652383330781800887472625870854978791598220148270836552739926161890163748714884629490037259756876618013658316800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) = N3.frac (-675881697398453414141978998164239570969249638258567047353693597912464821122539516614226935641347195814467874039792433265132753529857383040010252429373799611) (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (882347388154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-675881697398453414141978998164239570969249638258567047353693597912464821122539516614226935641347195814467874039792433265132753529857383040010252429373799611 : Int) * 882347388154 + (1 : Int) * 3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000) * (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) = (-675881697394972139853936863567256718789307202353882816355379320998021252269179300243563108485762499407773870332263727269751293089537571144688038029373799611 : Int) * 3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 * 882347388154 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) / q11EdgeS004G031082F00LogDown)) = N3.frac (-675881697394972139853936863567256718789307202353882816355379320998021252269179300243563108485762499407773870332263727269751293089537571144688038029373799611) (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-675881697394972139853936863567256718789307202353882816355379320998021252269179300243563108485762499407773870332263727269751293089537571144688038029373799611 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000) * (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Int) = (55776610380681356155913076332783086548261071161580898784547923803762330192255013920165520435862930454544307455761564227691372203861273731862120752719517364783265821 : Int) * 3071693275501653335950741029697673546566683315472606212308381095984851541187541037895855869179483133231146241004192406430260818298136326095608217600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) / q11EdgeS004G031082F00LogDown)) + ((q11EdgeS004G031082F00LogK : Rat) * L2.hi)) = N3.frac (55776610380681356155913076332783086548261071161580898784547923803762330192255013920165520435862930454544307455761564227691372203861273731862120752719517364783265821) (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2044438516448 : Int) * 29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 ≤ (55776610380607485668757033459135476968331480129580411564469960585300336772531419305125447200524291629928349853907717325050982446011661552187263181641168735757027299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23753897925450946305330826545023228332332251784233030658699686249757493882445092495046171213147559936649067131166167113765256091757703489724243787289101154358657024 rfl
  have hInt115 : (55776610380607485668757033459135476968331480129580411564469960585300336772531419305125447200524291629928349853907717325050982446011661552187263181641168735757027299 : Int) * 1099511627776 < ((2044438516448 : Int)+1) * 29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6243106718119887053563128823118114895858014968429139383374347890719571949464487953155546259308330036311345378640399355280259711935034069803180212710898845641342975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogK : Rat) * L2.lo))) = N3.frac (2044438516448) 1099511627776 := root129_rdn_cert (2044438516448 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2044438516452 : Int)-1) * 29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 < (55776610380681356155913076332783086548261071161580898784547923803762330192255013920165520435862930454544307455761564227691372203861273731862120752719517364783265821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14984343572285247147776864280315413712588860499253008490279863938416595563375365607878519437422810897092352771377202722934269765297521208454692517946580293015044095 rfl
  have hInt119 : (55776610380681356155913076332783086548261071161580898784547923803762330192255013920165520435862930454544307455761564227691372203861273731862120752719517364783265821 : Int) * 1099511627776 ≤ (2044438516452 : Int) * 29997004643570833358893955368141343228190266752662170042074034140477065831909580448201717472455889972960412509806566469045515803692737559527424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15012661071285586211117091087825929515601406253409161551794170202060470268534214840323198035033079075868059738429363746111246038395216351072731482053419706984955904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) / q11EdgeS004G031082F00LogDown)) + ((q11EdgeS004G031082F00LogK : Rat) * L2.hi))) = N3.frac (2044438516452) 1099511627776 := root129_rup_cert (2044438516452 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082F00LogPositive.lo = N3.frac (63888703639) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G031082F00LogPositive.hi = N3.frac (511109629113) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2044438516448 : Int) * 34359738368 = (63888703639 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogK : Rat) * L2.lo))) = q11EdgeS004G031082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2044438516452 : Int) * 274877906944 = (511109629113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082F00LogY * q11EdgeS004G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082F00LogY) * q11EdgeS004G031082F00LogP6) / ((1 : Rat) - (q11EdgeS004G031082F00LogY ^ 2))))) + ((q11EdgeS004G031082F00LogUp - q11EdgeS004G031082F00LogDown) / q11EdgeS004G031082F00LogDown)) + ((q11EdgeS004G031082F00LogK : Rat) * L2.hi))) = q11EdgeS004G031082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082F00LogValue : QI := ⟨((63888703639 : Rat) / 34359738368), ((511109629113 : Rat) / 274877906944)⟩
theorem q11EdgeS004G031082F00LogValue_exact : logI q11EdgeS004G031082F00LogArgument = q11EdgeS004G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082F00LogArgument q11EdgeS004G031082F00LogK q11EdgeS004G031082F00LogPositive q11EdgeS004G031082F00LogValue q11EdgeS004G031082F00LogK_exact q11EdgeS004G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00LogArgument = N3.frac (261875587460437660116530801330945018963076601) (40791084286778503195773189768040440025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40791084286778503195773189768040440025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40791084286778503195773189768040440024999999 rfl
  have hInt7 : (0 : Int) * 40791084286778503195773189768040440025000000 < (261875587460437660116530801330945018963076601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261875587460437660116530801330945018963076600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F00LogPositive.lo = N3.frac (63888703639) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G031082F00LogPositive.hi = N3.frac (511109629113) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G031082F00LogValue.lo = N3.frac (63888703639) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G031082F00LogValue.hi = N3.frac (511109629113) (274877906944) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (63888703639 : Int) * 34359738368 = (63888703639 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G031082F00LogPositive.lo = q11EdgeS004G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (511109629113 : Int) * 274877906944 = (511109629113 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G031082F00LogPositive.hi = q11EdgeS004G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082F00AtanMagnitude : Rat := ((15017099081279429093301 : Rat) / 6030117962650000000000)
def q11EdgeS004G031082F00AtanReduced : Rat := ((6030117962650000000000 : Rat) / 15017099081279429093301)
def q11EdgeS004G031082F00AtanRatio : Rat := ((-2956863155979429093301 : Rat) / 36064316125208858186602)
def q11EdgeS004G031082F00AtanDown : Rat := ((-11268428779 : Rat) / 137438953472)
def q11EdgeS004G031082F00AtanUp : Rat := ((-90147430231 : Rat) / 1099511627776)
def q11EdgeS004G031082F00AtanIndex : Nat := 2
theorem q11EdgeS004G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082F00AtanArgument = q11EdgeS004G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082F00AtanArgument = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (0 : Int) * 6030117962650000000000 ≤ (15017099081279429093301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15017099081279429093301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082F00AtanMagnitude = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15017099081279429093301 : Int) * 6030117962650000000000 = (15017099081279429093301 : Int) * 6030117962650000000000 := rfl
  have hBridge11 : q11EdgeS004G031082F00AtanArgument = q11EdgeS004G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082F00AtanMagnitude = q11EdgeS004G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G031082F00AtanMagnitude = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt5 : (1 : Int) * 6030117962650000000000 < (15017099081279429093301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8986981118629429093300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6030117962650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6030117962650000000000 * (15017099081279429093301 : Int) = (6030117962650000000000 : Int) * 1 * (15017099081279429093301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082F00AtanMagnitude) = N3.frac (6030117962650000000000) (15017099081279429093301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082F00AtanReduced = N3.frac (6030117962650000000000) (15017099081279429093301) := rfl
  have hInt14 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6030117962650000000000 : Int) * 15017099081279429093301 = (6030117962650000000000 : Int) * 15017099081279429093301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082F00AtanMagnitude) = q11EdgeS004G031082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082F00AtanIndex_exact : atIdx q11EdgeS004G031082F00AtanReduced = q11EdgeS004G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G031082F00AtanReduced = N3.frac (6030117962650000000000) (15017099081279429093301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (15017099081279429093301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15017099081279429093300 rfl
  have hInt12 : (1 : Int) * 15017099081279429093301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33223844619920570906699 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (15017099081279429093301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15017099081279429093300 rfl
  have hInt24 : (3 : Int) * 15017099081279429093301 ≤ (6030117962650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3189646457361712720097 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15017099081279429093301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15017099081279429093300 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6030117962650000000000 : Int) * 8 < (5 : Int) * 15017099081279429093301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26844551705197145466504 rfl
  have hBridge37 : q11EdgeS004G031082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G031082F00AtanIndex]
theorem q11EdgeS004G031082F00AtanRatio_exact : (q11EdgeS004G031082F00AtanReduced - (q11EdgeS004G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082F00AtanReduced * ((q11EdgeS004G031082F00AtanIndex : Rat) / 4)) = q11EdgeS004G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G031082F00AtanReduced = N3.frac (6030117962650000000000) (15017099081279429093301) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G031082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G031082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30034198162558858186602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6030117962650000000000 : Int) * 2 - (1 : Int) * 15017099081279429093301) * (30034198162558858186602 : Int) = (-2956863155979429093301 : Int) * 15017099081279429093301 * 2 := rfl
  have hBridge16 : (q11EdgeS004G031082F00AtanReduced - ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2956863155979429093301) (30034198162558858186602) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6030117962650000000000 : Int) * (1 : Int) * (15017099081279429093301 : Int) = (3015058981325000000000 : Int) * 15017099081279429093301 * 2 := rfl
  have hBridge22 : (q11EdgeS004G031082F00AtanReduced * ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3015058981325000000000) (15017099081279429093301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15017099081279429093301 + (3015058981325000000000 : Int) * 1) * (15017099081279429093301 : Int) = (18032158062604429093301 : Int) * 1 * 15017099081279429093301 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082F00AtanReduced * ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18032158062604429093301) (15017099081279429093301) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30034198162558858186602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15017099081279429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36064316125208858186602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18032158062604429093301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2956863155979429093301 : Int) * 15017099081279429093301 * (36064316125208858186602 : Int) = (-2956863155979429093301 : Int) * 30034198162558858186602 * (18032158062604429093301 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082F00AtanReduced - ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F00AtanReduced * ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2956863155979429093301) (36064316125208858186602) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082F00AtanRatio = N3.frac (-2956863155979429093301) (36064316125208858186602) := rfl
  have hInt35 : (36064316125208858186602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36064316125208858186602 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2956863155979429093301 : Int) * 36064316125208858186602 = (-2956863155979429093301 : Int) * 36064316125208858186602 := rfl
  have hBridge38 : ((q11EdgeS004G031082F00AtanReduced - ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082F00AtanReduced * ((q11EdgeS004G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082F00AtanDown_exact : rdn q11EdgeS004G031082F00AtanRatio = q11EdgeS004G031082F00AtanDown := by
  have hBridge1 : q11EdgeS004G031082F00AtanRatio = N3.frac (-2956863155979429093301) (36064316125208858186602) := rfl
  have hInt2 : 0 < (36064316125208858186602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90147430232 : Int) * 36064316125208858186602 ≤ (-2956863155979429093301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20235449858531545023088 rfl
  have hInt4 : (-2956863155979429093301 : Int) * 1099511627776 < ((-90147430232 : Int)+1) * 36064316125208858186602 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15828866266677313163513 rfl
  have hBridge5 : (rdn q11EdgeS004G031082F00AtanRatio) = N3.frac (-90147430232) 1099511627776 := root129_rdn_cert (-90147430232 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90147430232 : Int) * 137438953472 = (-11268428779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082F00AtanRatio) = q11EdgeS004G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082F00AtanUp_exact : rup q11EdgeS004G031082F00AtanRatio = q11EdgeS004G031082F00AtanUp := by
  have hBridge1 : q11EdgeS004G031082F00AtanRatio = N3.frac (-2956863155979429093301) (36064316125208858186602) := rfl
  have hInt2 : 0 < (36064316125208858186602 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90147430231 : Int)-1) * 36064316125208858186602 < (-2956863155979429093301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20235449858531545023087 rfl
  have hInt4 : (-2956863155979429093301 : Int) * 1099511627776 ≤ (-90147430231 : Int) * 36064316125208858186602 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15828866266677313163514 rfl
  have hBridge5 : (rup q11EdgeS004G031082F00AtanRatio) = N3.frac (-90147430231) 1099511627776 := root129_rup_cert (-90147430231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082F00AtanUp = N3.frac (-90147430231) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90147430231 : Int) * 1099511627776 = (-90147430231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082F00AtanRatio) = q11EdgeS004G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082F00AtanH0 : Rat := ((8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G031082F00AtanH1 : Rat := ((146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G031082F00AtanH2 : Rat := ((4648500365572025364637194291680553093883302572091211341356211195008077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G031082F00AtanH3 : Rat := ((35140708818603537502652087475549728364681430159 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G031082F00AtanH4 : Rat := ((206641327861937830525055 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082F00AtanP1 : Rat := ((126977487147395430841 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G031082F00AtanP2 : Rat := ((16123282242266971828670366166804013967281 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G031082F00AtanP3 : Rat := ((2047293863691283398574342500461874772403548913562564672313321 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G031082F00AtanP4 : Rat := ((259960230263801470852701636535041135932374864498764588597295665288874932938532961 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G031082F00AtanP5 : Rat := ((33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G031082F00AtanP6 : Rat := ((4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G031082F00AtanH6_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 6 0 = q11EdgeS004G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082F00AtanH5_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 5 1 = q11EdgeS004G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-126977487147395430841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH6)) = q11EdgeS004G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 5 0 q11EdgeS004G031082F00AtanH6 q11EdgeS004G031082F00AtanH5 q11EdgeS004G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb2c184d31718a4c : q11EdgeS004G031082F00AtanH4 = N3.frac (206641327861937830525055) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanH4_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 4 2 = q11EdgeS004G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH4 = N3.frac (206641327861937830525055) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb2c184d31718a4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-126977487147395430841 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-126977487147395430841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH5) = N3.frac (-126977487147395430841) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-126977487147395430841 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206641327861937830525055 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH5)) = N3.frac (206641327861937830525055) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206641327861937830525055 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206641327861937830525055 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH5)) = q11EdgeS004G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 4 1 q11EdgeS004G031082F00AtanH5 q11EdgeS004G031082F00AtanH4 q11EdgeS004G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4bece0b5a81ae615 : q11EdgeS004G031082F00AtanH3 = N3.frac (35140708818603537502652087475549728364681430159) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanH3_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 3 3 = q11EdgeS004G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH3 = N3.frac (35140708818603537502652087475549728364681430159) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4bece0b5a81ae615
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH4 = N3.frac (206641327861937830525055) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb2c184d31718a4c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-126977487147395430841 : Int) * (206641327861937830525055 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-26238796552709936220070038332182322970221255 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH4) = N3.frac (-26238796552709936220070038332182322970221255) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-26238796552709936220070038332182322970221255 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35140708818603537502652087475549728364681430159 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH4)) = N3.frac (35140708818603537502652087475549728364681430159) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35140708818603537502652087475549728364681430159 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35140708818603537502652087475549728364681430159 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH4)) = q11EdgeS004G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 3 2 q11EdgeS004G031082F00AtanH4 q11EdgeS004G031082F00AtanH3 q11EdgeS004G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e2f2bc319ab917e : q11EdgeS004G031082F00AtanH2 = N3.frac (4648500365572025364637194291680553093883302572091211341356211195008077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanH2_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 2 4 = q11EdgeS004G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH2 = N3.frac (4648500365572025364637194291680553093883302572091211341356211195008077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e2f2bc319ab917e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH3 = N3.frac (35140708818603537502652087475549728364681430159) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4bece0b5a81ae615
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-126977487147395430841 : Int) * (35140708818603537502652087475549728364681430159 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4462078902364595957773214429119584064866539822788568198997856133719 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH3) = N3.frac (-4462078902364595957773214429119584064866539822788568198997856133719) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4462078902364595957773214429119584064866539822788568198997856133719 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4648500365572025364637194291680553093883302572091211341356211195008077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH3)) = N3.frac (4648500365572025364637194291680553093883302572091211341356211195008077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4648500365572025364637194291680553093883302572091211341356211195008077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4648500365572025364637194291680553093883302572091211341356211195008077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH3)) = q11EdgeS004G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 2 3 q11EdgeS004G031082F00AtanH3 q11EdgeS004G031082F00AtanH2 q11EdgeS004G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_21055a1fb2a3cef5 : q11EdgeS004G031082F00AtanH1 = N3.frac (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanH1_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 1 5 = q11EdgeS004G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH1 = N3.frac (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21055a1fb2a3cef5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH2 = N3.frac (4648500365572025364637194291680553093883302572091211341356211195008077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7e2f2bc319ab917e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-126977487147395430841 : Int) * (4648500365572025364637194291680553093883302572091211341356211195008077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-590254895424084812449924279926021016907057777078883255300658427392176832502101977889902757 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH2) = N3.frac (-590254895424084812449924279926021016907057777078883255300658427392176832502101977889902757) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-590254895424084812449924279926021016907057777078883255300658427392176832502101977889902757 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH2)) = N3.frac (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH2)) = q11EdgeS004G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 1 4 q11EdgeS004G031082F00AtanH2 q11EdgeS004G031082F00AtanH1 q11EdgeS004G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7be711fef383572a : q11EdgeS004G031082F00AtanH0 = N3.frac (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanH0_exact : hsum (-q11EdgeS004G031082F00AtanDown ^ 2) 0 6 = q11EdgeS004G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge8 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (-126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082F00AtanH0 = N3.frac (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7be711fef383572a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082F00AtanH1 = N3.frac (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_21055a1fb2a3cef5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-126977487147395430841 : Int) * (146458279646221629540053498852125964983995816890680889837495730260377223244163766499724095323 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-18596904321407752792727457273629617770616389604909756210832700957135497117808124417846509919451148838762538056643 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH1) = N3.frac (-18596904321407752792727457273629617770616389604909756210832700957135497117808124417846509919451148838762538056643) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-18596904321407752792727457273629617770616389604909756210832700957135497117808124417846509919451148838762538056643 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH1)) = N3.frac (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082F00AtanDown ^ 2)) * q11EdgeS004G031082F00AtanH1)) = q11EdgeS004G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082F00AtanDown ^ 2) 0 5 q11EdgeS004G031082F00AtanH1 q11EdgeS004G031082F00AtanH0 q11EdgeS004G031082F00AtanH1_exact hBridge33
theorem q11EdgeS004G031082F00AtanP0_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee92131e81414017 : q11EdgeS004G031082F00AtanP1 = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP1_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP1 = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ee92131e81414017
  have hBridge2 : q11EdgeS004G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP0 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126977487147395430841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (126977487147395430841 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP0 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 0 q11EdgeS004G031082F00AtanP0 q11EdgeS004G031082F00AtanP1 q11EdgeS004G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ede113a4276f1d7 : q11EdgeS004G031082F00AtanP2 = N3.frac (16123282242266971828670366166804013967281) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP2_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP2 = N3.frac (16123282242266971828670366166804013967281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ede113a4276f1d7
  have hBridge2 : q11EdgeS004G031082F00AtanP1 = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ee92131e81414017
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126977487147395430841 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (16123282242266971828670366166804013967281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP1 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (16123282242266971828670366166804013967281) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16123282242266971828670366166804013967281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (16123282242266971828670366166804013967281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP1 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 1 q11EdgeS004G031082F00AtanP1 q11EdgeS004G031082F00AtanP2 q11EdgeS004G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48c94d23e66362f6 : q11EdgeS004G031082F00AtanP3 = N3.frac (2047293863691283398574342500461874772403548913562564672313321) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP3_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP3 = N3.frac (2047293863691283398574342500461874772403548913562564672313321) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48c94d23e66362f6
  have hBridge2 : q11EdgeS004G031082F00AtanP2 = N3.frac (16123282242266971828670366166804013967281) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ede113a4276f1d7
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16123282242266971828670366166804013967281 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2047293863691283398574342500461874772403548913562564672313321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP2 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (2047293863691283398574342500461874772403548913562564672313321) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2047293863691283398574342500461874772403548913562564672313321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2047293863691283398574342500461874772403548913562564672313321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP2 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 2 q11EdgeS004G031082F00AtanP2 q11EdgeS004G031082F00AtanP3 q11EdgeS004G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6dfdcb07581c54f : q11EdgeS004G031082F00AtanP4 = N3.frac (259960230263801470852701636535041135932374864498764588597295665288874932938532961) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP4_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP4 = N3.frac (259960230263801470852701636535041135932374864498764588597295665288874932938532961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6dfdcb07581c54f
  have hBridge2 : q11EdgeS004G031082F00AtanP3 = N3.frac (2047293863691283398574342500461874772403548913562564672313321) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_48c94d23e66362f6
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2047293863691283398574342500461874772403548913562564672313321 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (259960230263801470852701636535041135932374864498764588597295665288874932938532961 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP3 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (259960230263801470852701636535041135932374864498764588597295665288874932938532961) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259960230263801470852701636535041135932374864498764588597295665288874932938532961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (259960230263801470852701636535041135932374864498764588597295665288874932938532961 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP3 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 3 q11EdgeS004G031082F00AtanP3 q11EdgeS004G031082F00AtanP4 q11EdgeS004G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_240507bd1dfea59d : q11EdgeS004G031082F00AtanP5 = N3.frac (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP5_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP5 = N3.frac (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_240507bd1dfea59d
  have hBridge2 : q11EdgeS004G031082F00AtanP4 = N3.frac (259960230263801470852701636535041135932374864498764588597295665288874932938532961) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c6dfdcb07581c54f
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259960230263801470852701636535041135932374864498764588597295665288874932938532961 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP4 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP4 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 4 q11EdgeS004G031082F00AtanP4 q11EdgeS004G031082F00AtanP5 q11EdgeS004G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d304db120583f8aa : q11EdgeS004G031082F00AtanP6 = N3.frac (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanP6_exact : (q11EdgeS004G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G031082F00AtanP6 = N3.frac (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d304db120583f8aa
  have hBridge2 : q11EdgeS004G031082F00AtanP5 = N3.frac (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_240507bd1dfea59d
  have hBridge3 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11268428779 : Int) * (-11268428779 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (126977487147395430841 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082F00AtanDown ^ 2) = (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanDown) := pow_two q11EdgeS004G031082F00AtanDown
  have hBridge10 : (q11EdgeS004G031082F00AtanDown ^ 2) = N3.frac (126977487147395430841) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33009096797155807977038385850830372248226536860429081457787860622906978474543890319089054957074450201 : Int) * (126977487147395430841 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082F00AtanP5 * (q11EdgeS004G031082F00AtanDown ^ 2)) = N3.frac (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082F00AtanP5 * (q11EdgeS004G031082F00AtanDown ^ 2)) = q11EdgeS004G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082F00AtanDown ^ 2) 5 q11EdgeS004G031082F00AtanP5 q11EdgeS004G031082F00AtanP6 q11EdgeS004G031082F00AtanP5_exact hBridge19
def q11EdgeS004G031082F00AtanSeries : QI := ⟨((-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291 : Rat) / (45045 * 2 ^ 481)), ((-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G031082F00AtanShifted : QI := ⟨((10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G031082F00AtanPositive : QI := ⟨((6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Rat) / (859165191650390625 * 2 ^ 481)), ((31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G031082F00AtanValue : QI := ⟨((5106520061 : Rat) / 4294967296), ((653634567809 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_456a8558757bea07 : q11EdgeS004G031082F00AtanSeries.lo = N3.frac (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79a52b363c7d1d89 : q11EdgeS004G031082F00AtanSeries.hi = N3.frac (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanSeries_exact : atser q11EdgeS004G031082F00AtanRatio = q11EdgeS004G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082F00AtanRatio q11EdgeS004G031082F00AtanDown q11EdgeS004G031082F00AtanUp q11EdgeS004G031082F00AtanH0 q11EdgeS004G031082F00AtanP6 q11EdgeS004G031082F00AtanSeries
    q11EdgeS004G031082F00AtanDown_exact q11EdgeS004G031082F00AtanUp_exact q11EdgeS004G031082F00AtanH0_exact q11EdgeS004G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00AtanDown = N3.frac (-11268428779) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G031082F00AtanUp = N3.frac (-90147430231) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082F00AtanH0 = N3.frac (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7be711fef383572a
  have hBridge7 : q11EdgeS004G031082F00AtanP6 = N3.frac (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d304db120583f8aa
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11268428779 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11268428778 rfl
  have hBridge11 : q11EdgeS004G031082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11268428779 : Int) * (8314407946173396353075612017030424449282685403129634476237948832594587277432840970342311728189449772511027866387517 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-93690313781006582389170871615743872982882238103029189799790294277138300516651482429935590959319221380738269504472063329151743 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) = N3.frac (-93690313781006582389170871615743872982882238103029189799790294277138300516651482429935590959319221380738269504472063329151743) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G031082F00AtanDown) = N3.frac (11268428779) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11268428779) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11268428779 : Int) * (4191412164307983288467941438055835049032686932385914703940511066599508832753709390042465992200586780475140235289594049041 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) = N3.frac (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat)) = N3.frac (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-93690313781006582389170871615743872982882238103029189799790294277138300516651482429935590959319221380738269504472063329151743 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) - (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat))) = N3.frac (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-93690313781006582389170871615743872982882238103029189799790294277138300516651482429935590959319221380738269504472063329151743 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (47230629456938755507223210119475017475396805540594668384122519606837890998266596709757059818641881617793025521398092981440741750939 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-23006879873586042649825611590001980943572487332897107651198194426559261579836721455257939484325368524359335866512766794852895708792076921667418347021 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) + (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat))) = N3.frac (-23006879873586042649825611590001980943572487332897107651198194426559261579836721455257939484325368524359335866512766794852895708792076921667418347021) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-90147430231 : Int) * 137438953472 - (-11268428779 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G031082F00AtanUp - q11EdgeS004G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-23006879873586042649825611590001980943572487332897107651198194426559261579836721455257939484325368524359335866512766794852895708792076921667418347021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) + (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F00AtanUp - q11EdgeS004G031082F00AtanDown)) = N3.frac (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G031082F00AtanSeries.lo = N3.frac (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_456a8558757bea07
  have hBridge53 : q11EdgeS004G031082F00AtanSeries.hi = N3.frac (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_79a52b363c7d1d89
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) - (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat))) = q11EdgeS004G031082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G031082F00AtanDown * q11EdgeS004G031082F00AtanH0) + (((-q11EdgeS004G031082F00AtanDown) * q11EdgeS004G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G031082F00AtanUp - q11EdgeS004G031082F00AtanDown)) = q11EdgeS004G031082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_84f36f76404258d8 : q11EdgeS004G031082F00AtanShifted.lo = N3.frac (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9bf33f8ee707a8e : q11EdgeS004G031082F00AtanShifted.hi = N3.frac (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanShifted_exact : atanS q11EdgeS004G031082F00AtanReduced = q11EdgeS004G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082F00AtanReduced q11EdgeS004G031082F00AtanRatio q11EdgeS004G031082F00AtanIndex q11EdgeS004G031082F00AtanSeries q11EdgeS004G031082F00AtanShifted
    q11EdgeS004G031082F00AtanIndex_exact q11EdgeS004G031082F00AtanRatio_exact q11EdgeS004G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082F00AtanSeries.lo = N3.frac (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_456a8558757bea07
  have hBridge9 : q11EdgeS004G031082F00AtanSeries.hi = N3.frac (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_79a52b363c7d1d89
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-23006879873586369958087748175577646000418615294768212151060590747611163548897596841842557471840567140783879054752378100519758997576438306007752354291 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G031082F00AtanSeries.lo) = N3.frac (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-23006879873330257881576427118245775545710650112194296908290692535735982470289128512030845660448585119051511805491793765276690552659138905023973447181 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G031082F00AtanSeries.hi) = N3.frac (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082F00AtanShifted.lo = N3.frac (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84f36f76404258d8
  have hBridge21 : q11EdgeS004G031082F00AtanShifted.hi = N3.frac (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9bf33f8ee707a8e
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G031082F00AtanSeries.lo) = q11EdgeS004G031082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G031082F00AtanSeries.hi) = q11EdgeS004G031082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e38c61b70ba406ad : q11EdgeS004G031082F00AtanPositive.lo = N3.frac (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2865bf4f740667b7 : q11EdgeS004G031082F00AtanPositive.hi = N3.frac (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082F00AtanPositive_exact : atanP q11EdgeS004G031082F00AtanMagnitude = q11EdgeS004G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082F00AtanMagnitude q11EdgeS004G031082F00AtanReduced q11EdgeS004G031082F00AtanShifted q11EdgeS004G031082F00AtanPositive
    q11EdgeS004G031082F00AtanReduced_exact q11EdgeS004G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00AtanMagnitude = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (1 : Int) * 6030117962650000000000 < (15017099081279429093301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8986981118629429093300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082F00AtanShifted.lo = N3.frac (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84f36f76404258d8
  have hBridge24 : q11EdgeS004G031082F00AtanShifted.hi = N3.frac (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c9bf33f8ee707a8e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2048274954839698458903942928965183369517950179851836566123904019173668305333818919153954093492902771930497410209084737195745643023989588771019326579553314962022887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F00AtanShifted.hi) = N3.frac (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (10241374774174067543543861737241741909880597411385534988664832079115348102292666966269919092710346807722154330662201647049279395659839480220564675725473190103307901 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F00AtanShifted.lo) = N3.frac (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082F00AtanPositive.lo = N3.frac (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e38c61b70ba406ad
  have hBridge46 : q11EdgeS004G031082F00AtanPositive.hi = N3.frac (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2865bf4f740667b7
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082F00AtanShifted.hi) = q11EdgeS004G031082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082F00AtanShifted.lo) = q11EdgeS004G031082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082F00AtanValue_exact : atanI q11EdgeS004G031082F00AtanArgument = q11EdgeS004G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082F00AtanArgument q11EdgeS004G031082F00AtanMagnitude q11EdgeS004G031082F00AtanPositive q11EdgeS004G031082F00AtanValue
    q11EdgeS004G031082F00AtanMagnitude_exact q11EdgeS004G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00AtanArgument = N3.frac (15017099081279429093301) (6030117962650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6030117962650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030117962649999999999 rfl
  have hInt7 : (0 : Int) * 6030117962650000000000 ≤ (15017099081279429093301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15017099081279429093301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082F00AtanPositive.lo = N3.frac (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e38c61b70ba406ad
  have hBridge10 : q11EdgeS004G031082F00AtanPositive.hi = N3.frac (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2865bf4f740667b7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1307269135616 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2521817990000041908672280403264555506919377414569787839149407166827793426965616363548446556156505978164822471275350395681269772014313905022981164523367785721495552 rfl
  have hInt13 : (6377783449038896860924719040208442926925970116711146912924142237573885821656580481596441467442486941150552448528103994128178074498033517007153202656996627378724377 : Int) * 1099511627776 < ((1307269135616 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2842377393033095224452416222102921003794032136529746214288807144631742933780246305759994163924632474017733837942627560263762502784023680869575635476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G031082F00AtanPositive.lo) = N3.frac (1307269135616) 1099511627776 := root129_rdn_cert (1307269135616 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1307269135618 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12643410885767878698238310922764280781611458851538516826890775875866445682231737136274201612040991276562402112104464792272533233008806311160946858721459158923608063 rfl
  have hInt17 : (31888917245218909055733552993202218000667121487063569319343234443399910883995285395268547120985248324415805981025770470874903099680725497568923777327234961247742339 : Int) * 1099511627776 ≤ (1307269135618 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14177566029397806967385172204073101771955588903959153440300295681431236121497576210268001988364700984350379433985424987452628140982881618301837141278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G031082F00AtanPositive.hi) = N3.frac (1307269135618) 1099511627776 := root129_rup_cert (1307269135618 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082F00AtanValue.lo = N3.frac (5106520061) (4294967296) := rfl
  have hBridge20 : q11EdgeS004G031082F00AtanValue.hi = N3.frac (653634567809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1307269135616 : Int) * 4294967296 = (5106520061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082F00AtanPositive.lo) = q11EdgeS004G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1307269135618 : Int) * 549755813888 = (653634567809 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082F00AtanPositive.hi) = q11EdgeS004G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082F00 : EV := ⟨⟨((1052528751941 : Rat) / 1099511627776), ((263132187987 : Rat) / 274877906944)⟩, ⟨((63888703639 : Rat) / 68719476736), ((511109629113 : Rat) / 549755813888)⟩, ⟨((5106520061 : Rat) / 4294967296), ((653634567809 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082F00AtU_exact : edge q11EdgeS004G031082F00U q11EdgeS004G031082Y = q11EdgeS004G031082F00 := by
  refine q11Edge082_exact q11EdgeS004G031082F00U q11EdgeS004G031082Y q11EdgeS004G031082F00LogArgument q11EdgeS004G031082F00AtanArgument q11EdgeS004G031082F00LogValue q11EdgeS004G031082F00AtanValue q11EdgeS004G031082F00
    q11EdgeS004G031082F00LogArgument_exact q11EdgeS004G031082F00AtanArgument_exact q11EdgeS004G031082F00LogValue_exact q11EdgeS004G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082F00U = N3.frac (15017099081279429093301) (6386789826413462245000) := rfl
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
  have hInt18 : (0 : Int) * 6386789826413462245000 ≤ (15017099081279429093301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15017099081279429093301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082F00LogValue.lo = N3.frac (63888703639) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G031082F00LogValue.hi = N3.frac (511109629113) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (63888703639 : Int) * (68719476736 : Int) = (63888703639 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) = N3.frac (63888703639) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (511109629113 : Int) * (549755813888 : Int) = (511109629113 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) = N3.frac (511109629113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082F00AtanValue.lo = N3.frac (5106520061) (4294967296) := rfl
  have hBridge37 : q11EdgeS004G031082F00AtanValue.hi = N3.frac (653634567809) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((63888703639 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-4830773097 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (-4830773097) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (438896854893941397062491832320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15017099081279429093301 : Int) * (-4830773097 : Int) * (438896854893941397062491832320000 : Int) = (-72544198236828082403437573723197 : Int) * 6386789826413462245000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (-72544198236828082403437573723197) (438896854893941397062491832320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42861020985736464556883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (5106520061 : Int) * (42861020985736464556883968 : Int) = (48113934916357302690078125 : Int) * 1277357965282692449 * 4294967296 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.lo) = N3.frac (48113934916357302690078125) (42861020985736464556883968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (438896854893941397062491832320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42861020985736464556883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (438896854893941397062491832320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-72544198236828082403437573723197 : Int) * 42861020985736464556883968 + (48113934916357302690078125 : Int) * 438896854893941397062491832320000) * (438896854893941397062491832320000 : Int) = (420142495306670697142962426276803 : Int) * 438896854893941397062491832320000 * 42861020985736464556883968 := rfl
  have hBridge57 : ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.lo)) = N3.frac (420142495306670697142962426276803) (438896854893941397062491832320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((511109629113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-38646184775 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (-38646184775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15017099081279429093301 : Int) * (-38646184775 : Int) * (140446993566061247059997386342400 : Int) = (-23214143435184302405848846427691 : Int) * 6386789826413462245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (-23214143435184302405848846427691) (140446993566061247059997386342400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (653634567809 : Int) * (5486210686174267463281147904 : Int) = (6158583669303156803646640625 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.hi) = N3.frac (6158583669303156803646640625) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-23214143435184302405848846427691 : Int) * 5486210686174267463281147904 + (6158583669303156803646640625 : Int) * 140446993566061247059997386342400) * (140446993566061247059997386342400 : Int) = (134445598498976511767505153572309 : Int) * 140446993566061247059997386342400 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.hi)) = N3.frac (134445598498976511767505153572309) (140446993566061247059997386342400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (438896854893941397062491832320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1052528751941 : Int) * 438896854893941397062491832320000 ≤ (420142495306670697142962426276803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157621954280878043138215146160128 rfl
  have hInt80 : (420142495306670697142962426276803 : Int) * 1099511627776 < ((1052528751941 : Int)+1) * 438896854893941397062491832320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281274900613063353924276686159871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.lo))) = N3.frac (1052528751941) 1099511627776 := root129_rdn_cert (1052528751941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (140446993566061247059997386342400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1052528751948 : Int)-1) * 140446993566061247059997386342400 < (134445598498976511767505153572309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133423458858538190710074700201983 rfl
  have hInt84 : (134445598498976511767505153572309 : Int) * 1099511627776 ≤ (1052528751948 : Int) * 140446993566061247059997386342400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7023534707523056349922686140416 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.hi))) = N3.frac (1052528751948) 1099511627776 := root129_rup_cert (1052528751948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082F00.g.lo = N3.frac (1052528751941) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1052528751941 : Int) * 1099511627776 = (1052528751941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.lo))) = q11EdgeS004G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082F00.g.hi = N3.frac (263132187987) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1052528751948 : Int) * 274877906944 = (263132187987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082F00AtanValue.hi))) = q11EdgeS004G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082F00.l.lo = N3.frac (63888703639) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (63888703639 : Int) * 68719476736 = (63888703639 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.lo) = q11EdgeS004G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082F00.l.hi = N3.frac (511109629113) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (511109629113 : Int) * 549755813888 = (511109629113 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082F00LogValue.hi) = q11EdgeS004G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082F00.a.lo = N3.frac (5106520061) (4294967296) := rfl
  have hInt107 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5106520061 : Int) * 4294967296 = (5106520061 : Int) * 4294967296 := rfl
  have hBridge110 : q11EdgeS004G031082F00AtanValue.lo = q11EdgeS004G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082F00.a.hi = N3.frac (653634567809) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (653634567809 : Int) * 549755813888 = (653634567809 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082F00AtanValue.hi = q11EdgeS004G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082F00_exact : edge (q11EdgeS004G031082X + frequencyEdge 0) q11EdgeS004G031082Y = q11EdgeS004G031082F00 := by
  rw [q11EdgeS004G031082F00U_exact]
  exact q11EdgeS004G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
