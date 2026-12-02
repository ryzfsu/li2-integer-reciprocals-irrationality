/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P03U : Rat := ((3551405521250053311 : Rat) / 2014698759997351250)
def q11EdgeS002G031082P03LogArgument : Rat := ((12766644710969582239771986720342062721 : Rat) / 4059011093534864733318907015876562500)
def q11EdgeS002G031082P03AtanArgument : Rat := ((1183801840416684437 : Rat) / 130878881500000000)
theorem q11EdgeS002G031082P03U_exact : q11EdgeS002G031082X - pinnedEdge 3 = q11EdgeS002G031082P03U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (20 : Int) * 8058795039989405000) * (2014698759997351250 : Int) = (3551405521250053311 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 3) = N3.frac (3551405521250053311) (2014698759997351250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P03U = N3.frac (3551405521250053311) (2014698759997351250) := rfl
  have hInt9 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3551405521250053311 : Int) * 2014698759997351250 = (3551405521250053311 : Int) * 2014698759997351250 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 3) = q11EdgeS002G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P03LogArgument_exact : q11EdgeS002G031082P03U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P03LogArgument := by
  have hBridge1 : q11EdgeS002G031082P03U = N3.frac (3551405521250053311) (2014698759997351250) := rfl
  have hInt2 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3551405521250053311 : Int) * (3551405521250053311 : Int) * (4059011093534864733318907015876562500 : Int) = (12612481176365362859521986720342062721 : Int) * 2014698759997351250 * 2014698759997351250 := rfl
  have hBridge6 : (q11EdgeS002G031082P03U * q11EdgeS002G031082P03U) = N3.frac (12612481176365362859521986720342062721) (4059011093534864733318907015876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03U ^ 2) = (q11EdgeS002G031082P03U * q11EdgeS002G031082P03U) := pow_two q11EdgeS002G031082P03U
  have hBridge8 : (q11EdgeS002G031082P03U ^ 2) = N3.frac (12612481176365362859521986720342062721) (4059011093534864733318907015876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12612481176365362859521986720342062721 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 4059011093534864733318907015876562500) * (4059011093534864733318907015876562500 : Int) = (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P03U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P03LogArgument = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := rfl
  have hInt23 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 = (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 := rfl
  have hBridge26 : ((q11EdgeS002G031082P03U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P03AtanArgument_exact : q11EdgeS002G031082P03U / q11EdgeS002G031082Y = q11EdgeS002G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P03U = N3.frac (3551405521250053311) (2014698759997351250) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3551405521250053311 : Int) * 1611759007997881 * (130878881500000000 : Int) = (1183801840416684437 : Int) * 2014698759997351250 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P03U / q11EdgeS002G031082Y) = N3.frac (1183801840416684437) (130878881500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P03AtanArgument = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hInt10 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1183801840416684437 : Int) * 130878881500000000 = (1183801840416684437 : Int) * 130878881500000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P03U / q11EdgeS002G031082Y) = q11EdgeS002G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P03LogK : Int := 2
def q11EdgeS002G031082P03LogDown : Rat := ((432281225153 : Rat) / 549755813888)
def q11EdgeS002G031082P03LogUp : Rat := ((864562450307 : Rat) / 1099511627776)
def q11EdgeS002G031082P03LogY : Rat := ((-117474588735 : Rat) / 982037039041)
theorem q11EdgeS002G031082P03LogK_exact : logRed q11EdgeS002G031082P03LogArgument = q11EdgeS002G031082P03LogK := by
  have hBridge1 : q11EdgeS002G031082P03LogArgument = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := rfl
  have hInt2 : (4059011093534864733318907015876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1519681594971468685415242074476947681 : Int) * 12766644710969582239771986720342062721 + (-4779793538308464184823814296832764504 : Int) * 4059011093534864733318907015876562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P03LogArgument.num = (12766644710969582239771986720342062721 : Int) ∧ q11EdgeS002G031082P03LogArgument.den = (4059011093534864733318907015876562500 : Nat) := N3.canonical hInt2 (1519681594971468685415242074476947681) (-4779793538308464184823814296832764504) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12766644710969582239771986720342062721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12766644710969582239771986720342062721 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12766644710969582239771986720342062721 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 4059011093534864733318907015876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4059011093534864733318907015876562500 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4059011093534864733318907015876562500 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12766644710969582239771986720342062721 : Int) * 1 * (16236044374139458933275628063506250000 : Int) = (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P03LogArgument / pow2z (2 : Int)) = N3.frac (12766644710969582239771986720342062721) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12766644710969582239771986720342062721 : Int) * 3 ≤ (4 : Int) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26644243363649089013786552092998811837 rfl
  have hBridge42 : (q11EdgeS002G031082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt45 : (2 : Int) * 16236044374139458933275628063506250000 ≤ (12766644710969582239771986720342062721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5827845384629828852764704034013688163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12766644710969582239771986720342062721 : Int) - (Nat.log2 4059011093534864733318907015876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G031082P03LogDown_exact : rdn (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK) = q11EdgeS002G031082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogArgument = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := rfl
  have hInt10 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12766644710969582239771986720342062721 : Int) * 1 * (16236044374139458933275628063506250000 : Int) = (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK) = N3.frac (12766644710969582239771986720342062721) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16236044374139458933275628063506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864562450306 : Int) * 16236044374139458933275628063506250000 ≤ (12766644710969582239771986720342062721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13069576160559088512695796142785238496 rfl
  have hInt18 : (12766644710969582239771986720342062721 : Int) * 1099511627776 < ((864562450306 : Int)+1) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3166468213580370420579831920721011503 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK)) = N3.frac (864562450306) 1099511627776 := root129_rdn_cert (864562450306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P03LogDown = N3.frac (432281225153) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864562450306 : Int) * 549755813888 = (432281225153 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK)) = q11EdgeS002G031082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P03LogUp_exact : rup (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK) = q11EdgeS002G031082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogArgument = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := rfl
  have hInt10 : (4059011093534864733318907015876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12766644710969582239771986720342062721 : Int) * 1 * (16236044374139458933275628063506250000 : Int) = (12766644710969582239771986720342062721 : Int) * 4059011093534864733318907015876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK) = N3.frac (12766644710969582239771986720342062721) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16236044374139458933275628063506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864562450307 : Int)-1) * 16236044374139458933275628063506250000 < (12766644710969582239771986720342062721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13069576160559088512695796142785238495 rfl
  have hInt18 : (12766644710969582239771986720342062721 : Int) * 1099511627776 ≤ (864562450307 : Int) * 16236044374139458933275628063506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3166468213580370420579831920721011504 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK)) = N3.frac (864562450307) 1099511627776 := root129_rup_cert (864562450307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P03LogUp = N3.frac (864562450307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864562450307 : Int) * 1099511627776 = (864562450307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P03LogArgument / pow2z q11EdgeS002G031082P03LogK)) = q11EdgeS002G031082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P03LogY_exact : logCoordinate q11EdgeS002G031082P03LogDown = q11EdgeS002G031082P03LogY := by
  have hBridge1 : q11EdgeS002G031082P03LogDown = N3.frac (432281225153) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((432281225153 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-117474588735 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P03LogDown - (1 : Rat)) = N3.frac (-117474588735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((432281225153 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (982037039041 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P03LogDown + (1 : Rat)) = N3.frac (982037039041) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-117474588735 : Int) * 549755813888 * (982037039041 : Int) = (-117474588735 : Int) * 549755813888 * (982037039041 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P03LogDown - (1 : Rat)) / (q11EdgeS002G031082P03LogDown + (1 : Rat))) = N3.frac (-117474588735) (982037039041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P03LogDown = ((q11EdgeS002G031082P03LogDown - (1 : Rat)) / (q11EdgeS002G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P03LogDown = N3.frac (-117474588735) (982037039041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt23 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-117474588735 : Int) * 982037039041 = (-117474588735 : Int) * 982037039041 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P03LogDown = q11EdgeS002G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P03LogH0 : Rat := ((9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236 : Rat) / 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411)
def q11EdgeS002G031082P03LogH1 : Rat := ((9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091 : Rat) / 28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993)
def q11EdgeS002G031082P03LogH2 : Rat := ((9968409496098528220826245386972721530684004596571341035694190944617967776 : Rat) / 49332133555768350619224023570993480781293076673491036087647409001597603255)
def q11EdgeS002G031082P03LogH3 : Rat := ((10345870466731940013157124752148211233941950959671 : Rat) / 71614703451735305459747681741572617003893874635597)
def q11EdgeS002G031082P03LogH4 : Rat := ((10732566717518676640298516 : Rat) / 95475277858793041261768419)
def q11EdgeS002G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P03LogP1 : Rat := ((13800278998457388900225 : Rat) / 964396746048414558199681)
def q11EdgeS002G031082P03LogP2 : Rat := ((190447700435264072871595974555149035005050625 : Rat) / 930061083788770200775943918721722298751868501761)
def q11EdgeS002G031082P03LogP3 : Rat := ((2628231400621278907686293166492959160982483664846203882689198890625 : Rat) / 896947882832151829440436792199881468750783212245291565229952890938138241)
def q11EdgeS002G031082P03LogP4 : Rat := ((36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625 : Rat) / 865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121)
def q11EdgeS002G031082P03LogP5 : Rat := ((500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625 : Rat) / 834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401)
def q11EdgeS002G031082P03LogP6 : Rat := ((6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625 : Rat) / 804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081)
theorem q11EdgeS002G031082P03LogH6_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 6 0 = q11EdgeS002G031082P03LogH6 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P03LogH5_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 5 1 = q11EdgeS002G031082P03LogH5 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 964396746048414558199681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH6)) = q11EdgeS002G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 5 0 q11EdgeS002G031082P03LogH6 q11EdgeS002G031082P03LogH5 q11EdgeS002G031082P03LogH6_exact hBridge32
theorem q11EdgeS002G031082P03LogH4_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 4 2 = q11EdgeS002G031082P03LogH4 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH4 = N3.frac (10732566717518676640298516) (95475277858793041261768419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10608364206532560140196491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (1 : Int) * (10608364206532560140196491 : Int) = (13800278998457388900225 : Int) * 964396746048414558199681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH5) = N3.frac (13800278998457388900225) (10608364206532560140196491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10608364206532560140196491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95475277858793041261768419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10608364206532560140196491 + (13800278998457388900225 : Int) * 9) * (95475277858793041261768419 : Int) = (10732566717518676640298516 : Int) * 9 * 10608364206532560140196491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH5)) = N3.frac (10732566717518676640298516) (95475277858793041261768419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95475277858793041261768419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95475277858793041261768419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10732566717518676640298516 : Int) * 95475277858793041261768419 = (10732566717518676640298516 : Int) * 95475277858793041261768419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH5)) = q11EdgeS002G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 4 1 q11EdgeS002G031082P03LogH5 q11EdgeS002G031082P03LogH4 q11EdgeS002G031082P03LogH5_exact hBridge32
theorem q11EdgeS002G031082P03LogH3_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 3 3 = q11EdgeS002G031082P03LogH3 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH3 = N3.frac (10345870466731940013157124752148211233941950959671) (71614703451735305459747681741572617003893874635597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH4 = N3.frac (10732566717518676640298516) (95475277858793041261768419) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95475277858793041261768419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10230671921676472208535383105938945286270553519371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (10732566717518676640298516 : Int) * (10230671921676472208535383105938945286270553519371 : Int) = (16456935007923972088820235172752278238771062900 : Int) * 964396746048414558199681 * 95475277858793041261768419 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH4) = N3.frac (16456935007923972088820235172752278238771062900) (10230671921676472208535383105938945286270553519371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10230671921676472208535383105938945286270553519371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71614703451735305459747681741572617003893874635597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10230671921676472208535383105938945286270553519371 + (16456935007923972088820235172752278238771062900 : Int) * 7) * (71614703451735305459747681741572617003893874635597 : Int) = (10345870466731940013157124752148211233941950959671 : Int) * 7 * 10230671921676472208535383105938945286270553519371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH4)) = N3.frac (10345870466731940013157124752148211233941950959671) (71614703451735305459747681741572617003893874635597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71614703451735305459747681741572617003893874635597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71614703451735305459747681741572617003893874635597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10345870466731940013157124752148211233941950959671 : Int) * 71614703451735305459747681741572617003893874635597 = (10345870466731940013157124752148211233941950959671 : Int) * 71614703451735305459747681741572617003893874635597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH4)) = q11EdgeS002G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 3 2 q11EdgeS002G031082P03LogH4 q11EdgeS002G031082P03LogH3 q11EdgeS002G031082P03LogH4_exact hBridge32
theorem q11EdgeS002G031082P03LogH2_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 2 4 = q11EdgeS002G031082P03LogH2 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH2 = N3.frac (9968409496098528220826245386972721530684004596571341035694190944617967776) (49332133555768350619224023570993480781293076673491036087647409001597603255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH3 = N3.frac (10345870466731940013157124752148211233941950959671) (71614703451735305459747681741572617003893874635597) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71614703451735305459747681741572617003893874635597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9866426711153670123844804714198696156258615334698207217529481800319520651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (10345870466731940013157124752148211233941950959671 : Int) * (9866426711153670123844804714198696156258615334698207217529481800319520651 : Int) = (20396556988971619396288134554805074885077852374626763632941828859689425 : Int) * 964396746048414558199681 * 71614703451735305459747681741572617003893874635597 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH3) = N3.frac (20396556988971619396288134554805074885077852374626763632941828859689425) (9866426711153670123844804714198696156258615334698207217529481800319520651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9866426711153670123844804714198696156258615334698207217529481800319520651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49332133555768350619224023570993480781293076673491036087647409001597603255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9866426711153670123844804714198696156258615334698207217529481800319520651 + (20396556988971619396288134554805074885077852374626763632941828859689425 : Int) * 5) * (49332133555768350619224023570993480781293076673491036087647409001597603255 : Int) = (9968409496098528220826245386972721530684004596571341035694190944617967776 : Int) * 5 * 9866426711153670123844804714198696156258615334698207217529481800319520651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH3)) = N3.frac (9968409496098528220826245386972721530684004596571341035694190944617967776) (49332133555768350619224023570993480781293076673491036087647409001597603255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49332133555768350619224023570993480781293076673491036087647409001597603255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49332133555768350619224023570993480781293076673491036087647409001597603255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9968409496098528220826245386972721530684004596571341035694190944617967776 : Int) * 49332133555768350619224023570993480781293076673491036087647409001597603255 = (9968409496098528220826245386972721530684004596571341035694190944617967776 : Int) * 49332133555768350619224023570993480781293076673491036087647409001597603255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH3)) = q11EdgeS002G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 2 3 q11EdgeS002G031082P03LogH3 q11EdgeS002G031082P03LogH2 q11EdgeS002G031082P03LogH3_exact hBridge32
theorem q11EdgeS002G031082P03LogH1_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 1 5 = q11EdgeS002G031082P03LogH1 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH1 = N3.frac (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091) (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH2 = N3.frac (9968409496098528220826245386972721530684004596571341035694190944617967776) (49332133555768350619224023570993480781293076673491036087647409001597603255) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49332133555768350619224023570993480781293076673491036087647409001597603255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (9968409496098528220826245386972721530684004596571341035694190944617967776 : Int) * (9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331 : Int) = (27513366443406344360198338534439774811432862770318735191602144425136540059630706922367825829920 : Int) * 964396746048414558199681 * 49332133555768350619224023570993480781293076673491036087647409001597603255 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH2) = N3.frac (27513366443406344360198338534439774811432862770318735191602144425136540059630706922367825829920) (9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331 + (27513366443406344360198338534439774811432862770318735191602144425136540059630706922367825829920 : Int) * 3) * (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 : Int) = (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091 : Int) * 3 * 9515149815361760063623383236612310055372216811966121574918458741771339904839219952459639461112331 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH2)) = N3.frac (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091) (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091 : Int) * 28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 = (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091 : Int) * 28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH2)) = q11EdgeS002G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 1 4 q11EdgeS002G031082P03LogH2 q11EdgeS002G031082P03LogH1 q11EdgeS002G031082P03LogH2_exact hBridge32
theorem q11EdgeS002G031082P03LogH0_exact : hsum (q11EdgeS002G031082P03LogY ^ 2) 0 6 = q11EdgeS002G031082P03LogH0 := by
  have hBridge1 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt2 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge6 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge8 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P03LogH0 = N3.frac (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236) (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P03LogH1 = N3.frac (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091) (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993) := rfl
  have hInt19 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13800278998457388900225 : Int) * (9597689914691979096703978252215629379806515400277077780493265175046749525018112073226742938602091 : Int) * (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) = (44150266187810002534026820161923406210886281391197740259058639913979683218235950830656778023971404841976937700458456825 : Int) * 964396746048414558199681 * 28545449446085280190870149709836930166116650435898364724755376225314019714517659857378918383336993 := rfl
  have hBridge23 : ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH1) = N3.frac (44150266187810002534026820161923406210886281391197740259058639913979683218235950830656778023971404841976937700458456825) (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 + (44150266187810002534026820161923406210886281391197740259058639913979683218235950830656778023971404841976937700458456825 : Int) * 1) * (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) = (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236 : Int) * 1 * 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH1)) = N3.frac (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236) (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236 : Int) * 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 = (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236 : Int) * 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P03LogY ^ 2) * q11EdgeS002G031082P03LogH1)) = q11EdgeS002G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 0 5 q11EdgeS002G031082P03LogH1 q11EdgeS002G031082P03LogH0 q11EdgeS002G031082P03LogH1_exact hBridge32
theorem q11EdgeS002G031082P03LogP0_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P03LogP0 := by
  have hBridge1 : q11EdgeS002G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P03LogP1_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P03LogP1 := by
  have hBridge1 : q11EdgeS002G031082P03LogP1 = N3.frac (13800278998457388900225) (964396746048414558199681) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13800278998457388900225 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 1 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP0 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13800278998457388900225 : Int) * 964396746048414558199681 = (13800278998457388900225 : Int) * 964396746048414558199681 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP0 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 0 q11EdgeS002G031082P03LogP0 q11EdgeS002G031082P03LogP1 q11EdgeS002G031082P03LogP0_exact hBridge19
theorem q11EdgeS002G031082P03LogP2_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P03LogP2 := by
  have hBridge1 : q11EdgeS002G031082P03LogP2 = N3.frac (190447700435264072871595974555149035005050625) (930061083788770200775943918721722298751868501761) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP1 = N3.frac (13800278998457388900225) (964396746048414558199681) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (930061083788770200775943918721722298751868501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13800278998457388900225 : Int) * (13800278998457388900225 : Int) * (930061083788770200775943918721722298751868501761 : Int) = (190447700435264072871595974555149035005050625 : Int) * 964396746048414558199681 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP1 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (190447700435264072871595974555149035005050625) (930061083788770200775943918721722298751868501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (930061083788770200775943918721722298751868501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (930061083788770200775943918721722298751868501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190447700435264072871595974555149035005050625 : Int) * 930061083788770200775943918721722298751868501761 = (190447700435264072871595974555149035005050625 : Int) * 930061083788770200775943918721722298751868501761 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP1 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 1 q11EdgeS002G031082P03LogP1 q11EdgeS002G031082P03LogP2 q11EdgeS002G031082P03LogP1_exact hBridge19
theorem q11EdgeS002G031082P03LogP3_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P03LogP3 := by
  have hBridge1 : q11EdgeS002G031082P03LogP3 = N3.frac (2628231400621278907686293166492959160982483664846203882689198890625) (896947882832151829440436792199881468750783212245291565229952890938138241) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP2 = N3.frac (190447700435264072871595974555149035005050625) (930061083788770200775943918721722298751868501761) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (930061083788770200775943918721722298751868501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896947882832151829440436792199881468750783212245291565229952890938138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190447700435264072871595974555149035005050625 : Int) * (13800278998457388900225 : Int) * (896947882832151829440436792199881468750783212245291565229952890938138241 : Int) = (2628231400621278907686293166492959160982483664846203882689198890625 : Int) * 930061083788770200775943918721722298751868501761 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP2 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (2628231400621278907686293166492959160982483664846203882689198890625) (896947882832151829440436792199881468750783212245291565229952890938138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896947882832151829440436792199881468750783212245291565229952890938138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896947882832151829440436792199881468750783212245291565229952890938138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2628231400621278907686293166492959160982483664846203882689198890625 : Int) * 896947882832151829440436792199881468750783212245291565229952890938138241 = (2628231400621278907686293166492959160982483664846203882689198890625 : Int) * 896947882832151829440436792199881468750783212245291565229952890938138241 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP2 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 2 q11EdgeS002G031082P03LogP2 q11EdgeS002G031082P03LogP3 q11EdgeS002G031082P03LogP2_exact hBridge19
theorem q11EdgeS002G031082P03LogP4_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P03LogP4 := by
  have hBridge1 : q11EdgeS002G031082P03LogP4 = N3.frac (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625) (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP3 = N3.frac (2628231400621278907686293166492959160982483664846203882689198890625) (896947882832151829440436792199881468750783212245291565229952890938138241) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (896947882832151829440436792199881468750783212245291565229952890938138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2628231400621278907686293166492959160982483664846203882689198890625 : Int) * (13800278998457388900225 : Int) * (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 : Int) = (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625 : Int) * 896947882832151829440436792199881468750783212245291565229952890938138241 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP3 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625) (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625 : Int) * 865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 = (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625 : Int) * 865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP3 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 3 q11EdgeS002G031082P03LogP3 q11EdgeS002G031082P03LogP4 q11EdgeS002G031082P03LogP3_exact hBridge19
theorem q11EdgeS002G031082P03LogP5_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P03LogP5 := by
  have hBridge1 : q11EdgeS002G031082P03LogP5 = N3.frac (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625) (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP4 = N3.frac (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625) (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36270326601080083331510510499343324554907417776702755276254839899406424189819258812890625 : Int) * (13800278998457388900225 : Int) * (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 : Int) = (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625 : Int) * 865013619578341823965762112419300914124746982906011052265314431070121809530838177496330860101121 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP4 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625) (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625 : Int) * 834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 = (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625 : Int) * 834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP4 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 4 q11EdgeS002G031082P03LogP4 q11EdgeS002G031082P03LogP5 q11EdgeS002G031082P03LogP4_exact hBridge19
theorem q11EdgeS002G031082P03LogP6_exact : (q11EdgeS002G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P03LogP6 := by
  have hBridge1 : q11EdgeS002G031082P03LogP6 = N3.frac (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625) (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081) := rfl
  have hBridge2 : q11EdgeS002G031082P03LogP5 = N3.frac (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625) (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401) := rfl
  have hBridge3 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hInt4 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge8 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge10 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge9.trans hBridge8
  have hInt11 : (834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500540626460075842910803951272497121131909494181107228771214043022164425691464836801942171288546432021962890625 : Int) * (13800278998457388900225 : Int) * (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 : Int) = (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625 : Int) * 834216320008913999336878146978499042733965537184218690517276848923062060773843790355140619202840026686466450995369942401 * 964396746048414558199681 := rfl
  have hBridge15 : (q11EdgeS002G031082P03LogP5 * (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625) (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625 : Int) * 804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 = (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625 : Int) * 804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 := rfl
  have hBridge19 : (q11EdgeS002G031082P03LogP5 * (q11EdgeS002G031082P03LogY ^ 2)) = q11EdgeS002G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03LogY ^ 2) 5 q11EdgeS002G031082P03LogP5 q11EdgeS002G031082P03LogP6 q11EdgeS002G031082P03LogP5_exact hBridge19
def q11EdgeS002G031082P03LogPositive : QI := ⟨((629963272237 : Rat) / 549755813888), ((1259926544481 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P03LogPositive_exact : logPos q11EdgeS002G031082P03LogArgument q11EdgeS002G031082P03LogK = q11EdgeS002G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P03LogArgument q11EdgeS002G031082P03LogK q11EdgeS002G031082P03LogDown q11EdgeS002G031082P03LogUp q11EdgeS002G031082P03LogY q11EdgeS002G031082P03LogH0 q11EdgeS002G031082P03LogP6 q11EdgeS002G031082P03LogPositive
    q11EdgeS002G031082P03LogDown_exact q11EdgeS002G031082P03LogUp_exact q11EdgeS002G031082P03LogY_exact q11EdgeS002G031082P03LogH0_exact q11EdgeS002G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03LogDown = N3.frac (432281225153) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P03LogUp = N3.frac (864562450307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P03LogY = N3.frac (-117474588735) (982037039041) := rfl
  have hBridge7 : q11EdgeS002G031082P03LogH0 = N3.frac (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236) (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411) := rfl
  have hBridge8 : q11EdgeS002G031082P03LogP6 = N3.frac (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625) (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (432281225153 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432281225152 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (982037039041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982037039040 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-117474588735 : Int) * 1 < (0 : Int) * 982037039041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117474588734 rfl
  have hBridge16 : q11EdgeS002G031082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G031082P03LogY) = N3.frac (117474588735) (982037039041) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-117474588735) (982037039041))
  have hInt18 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-117474588735 : Int) * (9220529786285863995239686436925412876284507190417603335949103978067662351730517644737203589255211698393107898649527823236 : Int) * (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) = (-1083177944562749315984926161928170395511595917046458284794985030715251094772385475864163828801721859224091210752333342936588876846460 : Int) * 982037039041 * 9176379520098053992705659616763489470073620909026405595690045338153682668512281693906546811231240293551130960949069366411 := rfl
  have hBridge22 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0) = N3.frac (-1083177944562749315984926161928170395511595917046458284794985030715251094772385475864163828801721859224091210752333342936588876846460) (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1083177944562749315984926161928170395511595917046458284794985030715251094772385475864163828801721859224091210752333342936588876846460 : Int) * (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) = (-2166355889125498631969852323856340791023191834092916569589970061430502189544770951728327657603443718448182421504666685873177753692920 : Int) * 1 * 9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) = N3.frac (-2166355889125498631969852323856340791023191834092916569589970061430502189544770951728327657603443718448182421504666685873177753692920) (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790064023918529078128242224541673680461792776786407871657338866565409990559356081124584868603635499242762514553432768347192668905376952156020850527675696321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117474588735 : Int) * (6907600295211689467063621580700319877815264527708339988295099177221907241648637437139477868917945359650245977908931923338730712890625 : Int) * (790064023918529078128242224541673680461792776786407871657338866565409990559356081124584868603635499242762514553432768347192668905376952156020850527675696321 : Int) = (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 982037039041 * 804515504517079566530526719078181413664161539660804228109410334789749378111772377479544537960114733703438053797879010693281630355036339226574081 := rfl
  have hBridge32 : ((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) = N3.frac (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375) (790064023918529078128242224541673680461792776786407871657338866565409990559356081124584868603635499242762514553432768347192668905376952156020850527675696321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (982037039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-117474588735 : Int) * (-117474588735 : Int) * (964396746048414558199681 : Int) = (13800278998457388900225 : Int) * 982037039041 * 982037039041 := rfl
  have hBridge37 : (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) = N3.frac (13800278998457388900225) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G031082P03LogY ^ 2) = (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogY) := pow_two q11EdgeS002G031082P03LogY
  have hBridge39 : (q11EdgeS002G031082P03LogY ^ 2) = N3.frac (13800278998457388900225) (964396746048414558199681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 964396746048414558199681 - (13800278998457388900225 : Int) * 1) * (964396746048414558199681 : Int) = (950596467049957169299456 : Int) * 1 * 964396746048414558199681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2)) = N3.frac (950596467049957169299456) (964396746048414558199681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (790064023918529078128242224541673680461792776786407871657338866565409990559356081124584868603635499242762514553432768347192668905376952156020850527675696321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (964396746048414558199681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (778758403071720189811564348984626694864222358432616187314784618367901427813237159341682001817183802061303270231850240843605653445994314001142772923258372096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (950596467049957169299456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 964396746048414558199681 * (778758403071720189811564348984626694864222358432616187314784618367901427813237159341682001817183802061303270231850240843605653445994314001142772923258372096 : Int) = (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 790064023918529078128242224541673680461792776786407871657338866565409990559356081124584868603635499242762514553432768347192668905376952156020850527675696321 * (950596467049957169299456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))) = N3.frac (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375) (778758403071720189811564348984626694864222358432616187314784618367901427813237159341682001817183802061303270231850240843605653445994314001142772923258372096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (778758403071720189811564348984626694864222358432616187314784618367901427813237159341682001817183802061303270231850240843605653445994314001142772923258372096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * (389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 : Int) = (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 1 * 778758403071720189811564348984626694864222358432616187314784618367901427813237159341682001817183802061303270231850240843605653445994314001142772923258372096 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2)))) = N3.frac (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375) (389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G031082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G031082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G031082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((864562450307 : Int) * 549755813888 - (432281225153 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864562450306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (432281225153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (864562450306 : Int) = (1 : Int) * 1099511627776 * (432281225153 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) / q11EdgeS002G031082P03LogDown) = N3.frac (1) (864562450306) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2166355889125498631969852323856340791023191834092916569589970061430502189544770951728327657603443718448182421504666685873177753692920 : Int) * 389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 - (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851) * (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) = (-1029665127296710006081978803944050835644861606931942383192588437609521319758252814458928128564472491746927664733268299771260019328962467127909082860706728885 : Int) * 9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 * 389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) = N3.frac (-1029665127296710006081978803944050835644861606931942383192588437609521319758252814458928128564472491746927664733268299771260019328962467127909082860706728885) (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G031082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1029665127296710006081978803944050835644861606931942383192588437609521319758252814458928128564472491746927664733268299771260019328962467127909082860706728885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) * (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Int) = (2340350617597151431591220936301605064257902774269858081777096676764018758837533100993717025399687042931757314898067669705003590766923098730806917304190223922369026389329351 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogK : Rat) * L2.lo)) = N3.frac (2340350617597151431591220936301605064257902774269858081777096676764018758837533100993717025399687042931757314898067669705003590766923098730806917304190223922369026389329351) (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2166355889125498631969852323856340791023191834092916569589970061430502189544770951728327657603443718448182421504666685873177753692920 : Int) * 389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 + (811467503825757809907830273272440690929293650697771252154521489660180433044991946301084577483769870586114309696439672977329938593739534912109375 : Int) * 9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851) * (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) = (-1029665127278857720997812132126078569632867911731497922877237470062121846985728844931938305745848631042284727580373784957938346523461208478846813092640322635 : Int) * 9011544573033565492982813782289224006786080857781798181274565915079488113595720639226893122666587581436924296027245079794776341051851 * 389379201535860094905782174492313347432111179216308093657392309183950713906618579670841000908591901030651635115925120421802826722997157000571386461629186048 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) = N3.frac (-1029665127278857720997812132126078569632867911731497922877237470062121846985728844931938305745848631042284727580373784957938346523461208478846813092640322635) (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864562450306 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1029665127278857720997812132126078569632867911731497922877237470062121846985728844931938305745848631042284727580373784957938346523461208478846813092640322635 : Int) * 864562450306 + (1 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) * (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) = (-1029665127273903571976676074871341250889189155747835292560157860424663089839890417451834068547636570794535567903677295161040446959596187707460926080126415947 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 * 864562450306 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) / q11EdgeS002G031082P03LogDown)) = N3.frac (-1029665127273903571976676074871341250889189155747835292560157860424663089839890417451834068547636570794535567903677295161040446959596187707460926080126415947) (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G031082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1029665127273903571976676074871341250889189155747835292560157860424663089839890417451834068547636570794535567903677295161040446959596187707460926080126415947 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528) * (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Int) = (2340350617608026386822825069672242245942205895370731067748517452715221632057416556179197608458416944104943902636858194394150542605376692971819404223825162349346456018729529 : Int) * 4283171216894461043963603919415446821753222971379389030231315401023457852972804376379251009994510911337167986275176324639831093952968727006285251077921046528 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) / q11EdgeS002G031082P03LogDown)) + ((q11EdgeS002G031082P03LogK : Rat) * L2.hi)) = N3.frac (2340350617608026386822825069672242245942205895370731067748517452715221632057416556179197608458416944104943902636858194394150542605376692971819404223825162349346456018729529) (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259926544474 : Int) * 2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 ≤ (2340350617597151431591220936301605064257902774269858081777096676764018758837533100993717025399687042931757314898067669705003590766923098730806917304190223922369026389329351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1433804854042287965759912076600600468573716272676192423071648618387146702712296242545960822435531969386008040982325918825312539771457563793144549077967663495814634983653376 rfl
  have hInt115 : (2340350617597151431591220936301605064257902774269858081777096676764018758837533100993717025399687042931757314898067669705003590766923098730806917304190223922369026389329351 : Int) * 1099511627776 < ((1259926544474 : Int)+1) * 2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608570337119087577817093271326229261342485782005294197941666296804245172064927523961784448290915570581132150227074412976975083611572720614607130856496336504185365016346623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogK : Rat) * L2.lo))) = N3.frac (1259926544474) 1099511627776 := root129_rdn_cert (1259926544474 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259926544481 : Int)-1) * 2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 < (2340350617608026386822825069672242245942205895370731067748517452715221632057416556179197608458416944104943902636858194394150542605376692971819404223825162349346456018729529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136693435766222466296969145056800118894613844649742678523825006441011634047857523245171844130843899231779792175005344778373994046734608696353714998670226930096774267797503 rfl
  have hInt119 : (2340350617608026386822825069672242245942205895370731067748517452715221632057416556179197608458416944104943902636858194394150542605376692971819404223825162349346456018729529 : Int) * 1099511627776 ≤ (1259926544481 : Int) * 2042375191161375543577005347926829729916202054681486621013314915191391874777223766507745270726447539967140191209400331802287623383030284407751679934464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 905681755395153077280036202870029611021588210031743942489489908750380240729366243262573426595603640735360399034394987023913629336295675711397964935793773069903225732202496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) / q11EdgeS002G031082P03LogDown)) + ((q11EdgeS002G031082P03LogK : Rat) * L2.hi))) = N3.frac (1259926544481) 1099511627776 := root129_rup_cert (1259926544481 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G031082P03LogPositive.lo = N3.frac (629963272237) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G031082P03LogPositive.hi = N3.frac (1259926544481) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259926544474 : Int) * 549755813888 = (629963272237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogK : Rat) * L2.lo))) = q11EdgeS002G031082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259926544481 : Int) * 1099511627776 = (1259926544481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G031082P03LogY * q11EdgeS002G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G031082P03LogY) * q11EdgeS002G031082P03LogP6) / ((1 : Rat) - (q11EdgeS002G031082P03LogY ^ 2))))) + ((q11EdgeS002G031082P03LogUp - q11EdgeS002G031082P03LogDown) / q11EdgeS002G031082P03LogDown)) + ((q11EdgeS002G031082P03LogK : Rat) * L2.hi))) = q11EdgeS002G031082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G031082P03LogValue : QI := ⟨((629963272237 : Rat) / 549755813888), ((1259926544481 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G031082P03LogValue_exact : logI q11EdgeS002G031082P03LogArgument = q11EdgeS002G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P03LogArgument q11EdgeS002G031082P03LogK q11EdgeS002G031082P03LogPositive q11EdgeS002G031082P03LogValue q11EdgeS002G031082P03LogK_exact q11EdgeS002G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03LogArgument = N3.frac (12766644710969582239771986720342062721) (4059011093534864733318907015876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4059011093534864733318907015876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059011093534864733318907015876562499 rfl
  have hInt7 : (0 : Int) * 4059011093534864733318907015876562500 < (12766644710969582239771986720342062721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12766644710969582239771986720342062720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P03LogPositive.lo = N3.frac (629963272237) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G031082P03LogPositive.hi = N3.frac (1259926544481) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G031082P03LogValue.lo = N3.frac (629963272237) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G031082P03LogValue.hi = N3.frac (1259926544481) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (629963272237 : Int) * 549755813888 = (629963272237 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G031082P03LogPositive.lo = q11EdgeS002G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1259926544481 : Int) * 1099511627776 = (1259926544481 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G031082P03LogPositive.hi = q11EdgeS002G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P03AtanMagnitude : Rat := ((1183801840416684437 : Rat) / 130878881500000000)
def q11EdgeS002G031082P03AtanReduced : Rat := ((130878881500000000 : Rat) / 1183801840416684437)
def q11EdgeS002G031082P03AtanRatio : Rat := ((130878881500000000 : Rat) / 1183801840416684437)
def q11EdgeS002G031082P03AtanDown : Rat := ((121559915795 : Rat) / 1099511627776)
def q11EdgeS002G031082P03AtanUp : Rat := ((30389978949 : Rat) / 274877906944)
def q11EdgeS002G031082P03AtanIndex : Nat := 0
theorem q11EdgeS002G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P03AtanArgument = q11EdgeS002G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P03AtanArgument = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130878881500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130878881499999999 rfl
  have hInt5 : (0 : Int) * 130878881500000000 ≤ (1183801840416684437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183801840416684437 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P03AtanMagnitude = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hInt8 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1183801840416684437 : Int) * 130878881500000000 = (1183801840416684437 : Int) * 130878881500000000 := rfl
  have hBridge11 : q11EdgeS002G031082P03AtanArgument = q11EdgeS002G031082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P03AtanMagnitude = q11EdgeS002G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P03AtanMagnitude = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130878881500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130878881499999999 rfl
  have hInt5 : (1 : Int) * 130878881500000000 < (1183801840416684437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052922958916684436 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (130878881500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 130878881500000000 * (1183801840416684437 : Int) = (130878881500000000 : Int) * 1 * (1183801840416684437 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P03AtanMagnitude) = N3.frac (130878881500000000) (1183801840416684437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P03AtanReduced = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hInt14 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130878881500000000 : Int) * 1183801840416684437 = (130878881500000000 : Int) * 1183801840416684437 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P03AtanMagnitude) = q11EdgeS002G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P03AtanIndex_exact : atIdx q11EdgeS002G031082P03AtanReduced = q11EdgeS002G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P03AtanReduced = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1183801840416684437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183801840416684436 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (130878881500000000 : Int) * 8 < (1 : Int) * 1183801840416684437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136770788416684436 rfl
  have hBridge13 : q11EdgeS002G031082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082P03AtanIndex]
theorem q11EdgeS002G031082P03AtanRatio_exact : (q11EdgeS002G031082P03AtanReduced - (q11EdgeS002G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P03AtanReduced * ((q11EdgeS002G031082P03AtanIndex : Rat) / 4)) = q11EdgeS002G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P03AtanReduced = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((130878881500000000 : Int) * 1 - (0 : Int) * 1183801840416684437) * (1183801840416684437 : Int) = (130878881500000000 : Int) * 1183801840416684437 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082P03AtanReduced - ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (130878881500000000) (1183801840416684437) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130878881500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1183801840416684437 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082P03AtanReduced * ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P03AtanReduced * ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (130878881500000000 : Int) * 1 * (1183801840416684437 : Int) = (130878881500000000 : Int) * 1183801840416684437 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P03AtanReduced - ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P03AtanReduced * ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (130878881500000000) (1183801840416684437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P03AtanRatio = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hInt35 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1183801840416684437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (130878881500000000 : Int) * 1183801840416684437 = (130878881500000000 : Int) * 1183801840416684437 := rfl
  have hBridge38 : ((q11EdgeS002G031082P03AtanReduced - ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P03AtanReduced * ((q11EdgeS002G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P03AtanDown_exact : rdn q11EdgeS002G031082P03AtanRatio = q11EdgeS002G031082P03AtanDown := by
  have hBridge1 : q11EdgeS002G031082P03AtanRatio = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hInt2 : 0 < (1183801840416684437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121559915795 : Int) * 1183801840416684437 ≤ (130878881500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 549024669193017585 rfl
  have hInt4 : (130878881500000000 : Int) * 1099511627776 < ((121559915795 : Int)+1) * 1183801840416684437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634777171223666851 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P03AtanRatio) = N3.frac (121559915795) 1099511627776 := root129_rdn_cert (121559915795 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121559915795 : Int) * 1099511627776 = (121559915795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P03AtanRatio) = q11EdgeS002G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P03AtanUp_exact : rup q11EdgeS002G031082P03AtanRatio = q11EdgeS002G031082P03AtanUp := by
  have hBridge1 : q11EdgeS002G031082P03AtanRatio = N3.frac (130878881500000000) (1183801840416684437) := rfl
  have hInt2 : 0 < (1183801840416684437 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121559915796 : Int)-1) * 1183801840416684437 < (130878881500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549024669193017584 rfl
  have hInt4 : (130878881500000000 : Int) * 1099511627776 ≤ (121559915796 : Int) * 1183801840416684437 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634777171223666852 rfl
  have hBridge5 : (rup q11EdgeS002G031082P03AtanRatio) = N3.frac (121559915796) 1099511627776 := root129_rup_cert (121559915796 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P03AtanUp = N3.frac (30389978949) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121559915796 : Int) * 274877906944 = (30389978949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P03AtanRatio) = q11EdgeS002G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P03AtanH0 : Rat := ((1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G031082P03AtanH1 : Rat := ((489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G031082P03AtanH2 : Rat := ((1213835442915753978640309200703826548417633212641433402453602168844615764893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G031082P03AtanH3 : Rat := ((143326884949744666888894189945961817834597946641199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G031082P03AtanH4 : Rat := ((13165192697608133507429711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P03AtanP1 : Rat := ((14776813128087490482025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082P03AtanP2 : Rat := ((218354206222418805390731790632844966848100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082P03AtanP3 : Rat := ((3226579301080561406166428368995430726939697083311640468636953765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082P03AtanP4 : Rat := ((47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082P03AtanP5 : Rat := ((704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082P03AtanP6 : Rat := ((10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082P03AtanH6_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 6 0 = q11EdgeS002G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P03AtanH5_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 5 1 = q11EdgeS002G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14776813128087490482025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH6)) = q11EdgeS002G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 5 0 q11EdgeS002G031082P03AtanH6 q11EdgeS002G031082P03AtanH5 q11EdgeS002G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d23fe7507ded6aa0 : q11EdgeS002G031082P03AtanH4 = N3.frac (13165192697608133507429711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanH4_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 4 2 = q11EdgeS002G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH4 = N3.frac (13165192697608133507429711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d23fe7507ded6aa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14776813128087490482025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14776813128087490482025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH5) = N3.frac (-14776813128087490482025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14776813128087490482025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165192697608133507429711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH5)) = N3.frac (13165192697608133507429711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165192697608133507429711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165192697608133507429711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH5)) = q11EdgeS002G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 4 1 q11EdgeS002G031082P03AtanH5 q11EdgeS002G031082P03AtanH4 q11EdgeS002G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f484939d54f9b648 : q11EdgeS002G031082P03AtanH3 = N3.frac (143326884949744666888894189945961817834597946641199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanH3_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 3 3 = q11EdgeS002G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH3 = N3.frac (143326884949744666888894189945961817834597946641199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f484939d54f9b648
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH4 = N3.frac (13165192697608133507429711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d23fe7507ded6aa0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14776813128087490482025 : Int) * (13165192697608133507429711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194539592287817430467229784707171587334196444775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH4) = N3.frac (-194539592287817430467229784707171587334196444775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194539592287817430467229784707171587334196444775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143326884949744666888894189945961817834597946641199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH4)) = N3.frac (143326884949744666888894189945961817834597946641199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143326884949744666888894189945961817834597946641199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143326884949744666888894189945961817834597946641199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH4)) = q11EdgeS002G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 3 2 q11EdgeS002G031082P03AtanH4 q11EdgeS002G031082P03AtanH3 q11EdgeS002G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8dda9edb8c4ed546 : q11EdgeS002G031082P03AtanH2 = N3.frac (1213835442915753978640309200703826548417633212641433402453602168844615764893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanH2_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 2 4 = q11EdgeS002G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH2 = N3.frac (1213835442915753978640309200703826548417633212641433402453602168844615764893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8dda9edb8c4ed546
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH3 = N3.frac (143326884949744666888894189945961817834597946641199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f484939d54f9b648
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14776813128087490482025 : Int) * (143326884949744666888894189945961817834597946641199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2117914595133272352183193462203196610162625578674107104934185730233947975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH3) = N3.frac (-2117914595133272352183193462203196610162625578674107104934185730233947975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2117914595133272352183193462203196610162625578674107104934185730233947975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213835442915753978640309200703826548417633212641433402453602168844615764893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH3)) = N3.frac (1213835442915753978640309200703826548417633212641433402453602168844615764893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213835442915753978640309200703826548417633212641433402453602168844615764893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213835442915753978640309200703826548417633212641433402453602168844615764893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH3)) = q11EdgeS002G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 2 3 q11EdgeS002G031082P03AtanH3 q11EdgeS002G031082P03AtanH2 q11EdgeS002G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1065a572c6234aa2 : q11EdgeS002G031082P03AtanH1 = N3.frac (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanH1_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 1 5 = q11EdgeS002G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH1 = N3.frac (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1065a572c6234aa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH2 = N3.frac (1213835442915753978640309200703826548417633212641433402453602168844615764893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8dda9edb8c4ed546
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14776813128087490482025 : Int) * (1213835442915753978640309200703826548417633212641433402453602168844615764893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3587323901643081407518016254799408637311446067446359877779548854267998459647288957180080528509665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH2) = N3.frac (-3587323901643081407518016254799408637311446067446359877779548854267998459647288957180080528509665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3587323901643081407518016254799408637311446067446359877779548854267998459647288957180080528509665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH2)) = N3.frac (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH2)) = q11EdgeS002G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 1 4 q11EdgeS002G031082P03AtanH2 q11EdgeS002G031082P03AtanH1 q11EdgeS002G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d97db3102f29fa87 : q11EdgeS002G031082P03AtanH0 = N3.frac (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanH0_exact : hsum (-q11EdgeS002G031082P03AtanDown ^ 2) 0 6 = q11EdgeS002G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge8 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (-14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P03AtanH0 = N3.frac (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d97db3102f29fa87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P03AtanH1 = N3.frac (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1065a572c6234aa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14776813128087490482025 : Int) * (489825681396087147625731997870367129835913298596940429979987062552664758195680678098124161553839391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7238062559328101015841558356235191673126148810230113140012591677607533619494876303659073354422550534874969429308022446775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH1) = N3.frac (-7238062559328101015841558356235191673126148810230113140012591677607533619494876303659073354422550534874969429308022446775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7238062559328101015841558356235191673126148810230113140012591677607533619494876303659073354422550534874969429308022446775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH1)) = N3.frac (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P03AtanDown ^ 2)) * q11EdgeS002G031082P03AtanH1)) = q11EdgeS002G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P03AtanDown ^ 2) 0 5 q11EdgeS002G031082P03AtanH1 q11EdgeS002G031082P03AtanH0 q11EdgeS002G031082P03AtanH1_exact hBridge33
theorem q11EdgeS002G031082P03AtanP0_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19691e66195e6372 : q11EdgeS002G031082P03AtanP1 = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP1_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP1 = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19691e66195e6372
  have hBridge2 : q11EdgeS002G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP0 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14776813128087490482025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14776813128087490482025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP0 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 0 q11EdgeS002G031082P03AtanP0 q11EdgeS002G031082P03AtanP1 q11EdgeS002G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e2aa5db726e987a : q11EdgeS002G031082P03AtanP2 = N3.frac (218354206222418805390731790632844966848100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP2_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP2 = N3.frac (218354206222418805390731790632844966848100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e2aa5db726e987a
  have hBridge2 : q11EdgeS002G031082P03AtanP1 = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19691e66195e6372
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14776813128087490482025 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (218354206222418805390731790632844966848100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP1 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (218354206222418805390731790632844966848100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218354206222418805390731790632844966848100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (218354206222418805390731790632844966848100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP1 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 1 q11EdgeS002G031082P03AtanP1 q11EdgeS002G031082P03AtanP2 q11EdgeS002G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6cb4dd092d517a0 : q11EdgeS002G031082P03AtanP3 = N3.frac (3226579301080561406166428368995430726939697083311640468636953765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP3_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP3 = N3.frac (3226579301080561406166428368995430726939697083311640468636953765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6cb4dd092d517a0
  have hBridge2 : q11EdgeS002G031082P03AtanP2 = N3.frac (218354206222418805390731790632844966848100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e2aa5db726e987a
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218354206222418805390731790632844966848100625 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3226579301080561406166428368995430726939697083311640468636953765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP2 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (3226579301080561406166428368995430726939697083311640468636953765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3226579301080561406166428368995430726939697083311640468636953765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3226579301080561406166428368995430726939697083311640468636953765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP2 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 2 q11EdgeS002G031082P03AtanP2 q11EdgeS002G031082P03AtanP3 q11EdgeS002G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ccf2313f66a60d72 : q11EdgeS002G031082P03AtanP4 = N3.frac (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP4_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP4 = N3.frac (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccf2313f66a60d72
  have hBridge2 : q11EdgeS002G031082P03AtanP3 = N3.frac (3226579301080561406166428368995430726939697083311640468636953765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6cb4dd092d517a0
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3226579301080561406166428368995430726939697083311640468636953765625 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP3 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP3 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 3 q11EdgeS002G031082P03AtanP3 q11EdgeS002G031082P03AtanP4 q11EdgeS002G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_359f8e253b3079fd : q11EdgeS002G031082P03AtanP5 = N3.frac (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP5_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP5 = N3.frac (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_359f8e253b3079fd
  have hBridge2 : q11EdgeS002G031082P03AtanP4 = N3.frac (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccf2313f66a60d72
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47678559375022599350593644796626421563233143924345208843097032677711079104682170125390625 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP4 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP4 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 4 q11EdgeS002G031082P03AtanP4 q11EdgeS002G031082P03AtanP5 q11EdgeS002G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5381ee5f6cbe3c86 : q11EdgeS002G031082P03AtanP6 = N3.frac (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanP6_exact : (q11EdgeS002G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P03AtanP6 = N3.frac (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5381ee5f6cbe3c86
  have hBridge2 : q11EdgeS002G031082P03AtanP5 = N3.frac (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_359f8e253b3079fd
  have hBridge3 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121559915795 : Int) * (121559915795 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14776813128087490482025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P03AtanDown ^ 2) = (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanDown) := pow_two q11EdgeS002G031082P03AtanDown
  have hBridge10 : (q11EdgeS002G031082P03AtanDown ^ 2) = N3.frac (14776813128087490482025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (704537162101132841522514754986610086220404281982395842615975087104027918687934096560953142126818480472666015625 : Int) * (14776813128087490482025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P03AtanP5 * (q11EdgeS002G031082P03AtanDown ^ 2)) = N3.frac (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P03AtanP5 * (q11EdgeS002G031082P03AtanDown ^ 2)) = q11EdgeS002G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P03AtanDown ^ 2) 5 q11EdgeS002G031082P03AtanP5 q11EdgeS002G031082P03AtanP6 q11EdgeS002G031082P03AtanP5_exact hBridge19
def q11EdgeS002G031082P03AtanSeries : QI := ⟨((3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Rat) / (9009 * 2 ^ 520)), ((3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G031082P03AtanShifted : QI := ⟨((3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Rat) / (9009 * 2 ^ 520)), ((3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G031082P03AtanPositive : QI := ⟨((4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G031082P03AtanValue : QI := ⟨((200755073611 : Rat) / 137438953472), ((803020294445 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cbbfce2c57f6bd9a : q11EdgeS002G031082P03AtanSeries.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_674f268c06d28c59 : q11EdgeS002G031082P03AtanSeries.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanSeries_exact : atser q11EdgeS002G031082P03AtanRatio = q11EdgeS002G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P03AtanRatio q11EdgeS002G031082P03AtanDown q11EdgeS002G031082P03AtanUp q11EdgeS002G031082P03AtanH0 q11EdgeS002G031082P03AtanP6 q11EdgeS002G031082P03AtanSeries
    q11EdgeS002G031082P03AtanDown_exact q11EdgeS002G031082P03AtanUp_exact q11EdgeS002G031082P03AtanH0_exact q11EdgeS002G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03AtanDown = N3.frac (121559915795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P03AtanUp = N3.frac (30389978949) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G031082P03AtanH0 = N3.frac (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d97db3102f29fa87
  have hBridge7 : q11EdgeS002G031082P03AtanP6 = N3.frac (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5381ee5f6cbe3c86
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121559915795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121559915795 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (121559915795 : Int) * (1782261102954899551615710427841852037237359965620421781251634342405061268438176071574685156468712966650205928747805990462793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (216651509599901415177089015807558957223422681848922566661332580368889445573160574424002620673973147778023675917993065991653690160515435 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) = N3.frac (216651509599901415177089015807558957223422681848922566661332580368889445573160574424002620673973147778023675917993065991653690160515435) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121559915795 : Int) * (10410813986161524132198593213163206137082835184329030733081376364474570947882503857185776902431971848319616507383184724543867431640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) = N3.frac (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat)) = N3.frac (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((216651509599901415177089015807558957223422681848922566661332580368889445573160574424002620673973147778023675917993065991653690160515435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) - ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat))) = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((216651509599901415177089015807558957223422681848922566661332580368889445573160574424002620673973147778023675917993065991653690160515435 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1265537671515203168778921439209577823616016671946900279487339231748232073843350502433265745931286428597543094884191930914482794773877293701171875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3404902849580374767290287284473995330901627178316653643206281285780317475116139768488691796912379886962760194494826326722181968342026972943200093868741803854655 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) + ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat))) = N3.frac (3404902849580374767290287284473995330901627178316653643206281285780317475116139768488691796912379886962760194494826326722181968342026972943200093868741803854655) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30389978949 : Int) * 1099511627776 - (121559915795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G031082P03AtanUp - q11EdgeS002G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3404902849580374767290287284473995330901627178316653643206281285780317475116139768488691796912379886962760194494826326722181968342026972943200093868741803854655 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) + ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P03AtanUp - q11EdgeS002G031082P03AtanDown)) = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082P03AtanSeries.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbbfce2c57f6bd9a
  have hBridge52 : q11EdgeS002G031082P03AtanSeries.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674f268c06d28c59
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) - ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat))) = q11EdgeS002G031082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanH0) + ((q11EdgeS002G031082P03AtanDown * q11EdgeS002G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P03AtanUp - q11EdgeS002G031082P03AtanDown)) = q11EdgeS002G031082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b5cf032cfe68d1a : q11EdgeS002G031082P03AtanShifted.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dced6c6607547ae4 : q11EdgeS002G031082P03AtanShifted.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanShifted_exact : atanS q11EdgeS002G031082P03AtanReduced = q11EdgeS002G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P03AtanReduced q11EdgeS002G031082P03AtanRatio q11EdgeS002G031082P03AtanIndex q11EdgeS002G031082P03AtanSeries q11EdgeS002G031082P03AtanShifted
    q11EdgeS002G031082P03AtanIndex_exact q11EdgeS002G031082P03AtanRatio_exact q11EdgeS002G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03AtanSeries.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbbfce2c57f6bd9a
  have hBridge5 : q11EdgeS002G031082P03AtanSeries.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674f268c06d28c59
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082P03AtanSeries.lo) = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082P03AtanSeries.hi) = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082P03AtanShifted.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b5cf032cfe68d1a
  have hBridge17 : q11EdgeS002G031082P03AtanShifted.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dced6c6607547ae4
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082P03AtanSeries.lo) = q11EdgeS002G031082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082P03AtanSeries.hi) = q11EdgeS002G031082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_502d78d5fa043566 : q11EdgeS002G031082P03AtanPositive.lo = N3.frac (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_819f2efff8847c49 : q11EdgeS002G031082P03AtanPositive.hi = N3.frac (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P03AtanPositive_exact : atanP q11EdgeS002G031082P03AtanMagnitude = q11EdgeS002G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P03AtanMagnitude q11EdgeS002G031082P03AtanReduced q11EdgeS002G031082P03AtanShifted q11EdgeS002G031082P03AtanPositive
    q11EdgeS002G031082P03AtanReduced_exact q11EdgeS002G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03AtanMagnitude = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130878881500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130878881499999999 rfl
  have hInt7 : (1 : Int) * 130878881500000000 < (1183801840416684437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052922958916684436 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P03AtanShifted.lo = N3.frac (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b5cf032cfe68d1a
  have hBridge24 : q11EdgeS002G031082P03AtanShifted.hi = N3.frac (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dced6c6607547ae4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3404902849608498599980084058486512140344833813565142763873550010878407620165404742483719065384043724645259193663005207544654720607692063756094802031066172050239 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P03AtanShifted.hi) = N3.frac (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3404902849578620732077567212882067745786882703453121844098962881992948022940936718834344913116007380638899431504790131992672478325779499789643499939671979635905 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P03AtanShifted.lo) = N3.frac (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P03AtanPositive.lo = N3.frac (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_502d78d5fa043566
  have hBridge46 : q11EdgeS002G031082P03AtanPositive.hi = N3.frac (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_819f2efff8847c49
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P03AtanShifted.hi) = q11EdgeS002G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P03AtanShifted.lo) = q11EdgeS002G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P03AtanValue_exact : atanI q11EdgeS002G031082P03AtanArgument = q11EdgeS002G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P03AtanArgument q11EdgeS002G031082P03AtanMagnitude q11EdgeS002G031082P03AtanPositive q11EdgeS002G031082P03AtanValue
    q11EdgeS002G031082P03AtanMagnitude_exact q11EdgeS002G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03AtanArgument = N3.frac (1183801840416684437) (130878881500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130878881500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130878881499999999 rfl
  have hInt7 : (0 : Int) * 130878881500000000 ≤ (1183801840416684437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183801840416684437 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P03AtanPositive.lo = N3.frac (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_502d78d5fa043566
  have hBridge10 : q11EdgeS002G031082P03AtanPositive.hi = N3.frac (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_819f2efff8847c49
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1606040588888 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 743806714661906595153193085085103142078525501315099083341109232061692807862917767829403862784664265884756556754203645229169233916077893029964726357635774400112748749737951232 rfl
  have hInt13 : (4307557755939091630716952042138925930442966467956335533223526808840534667011962003487369929794947665624592598469929161558527593522273637732611054189818393258109921110735843057 : Int) * 1099511627776 < ((1606040588888 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2205190883991727615541689512786880934153447317965097985504387961456114129318053538664934163391742789292477256976315222743034592506110257571778944147633063999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P03AtanPositive.lo) = N3.frac (1606040588888) 1099511627776 := root129_rdn_cert (1606040588888 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1606040588890 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 927730653595508524126761519108989955826001706013489875828367079510146888762579475903687271371221623632756942048672939115796172528447104164375984716946859705878453218101428223 rfl
  have hInt17 : (4307557755941941006256457929256763459803130249204364440857359548235002706840029289683971849790838287996293849658685406767883748770460435026425940479998390752292765134648905999 : Int) * 1099511627776 ≤ (1606040588890 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2021266945058125686568121078762994120405971113266707193017130114007660048418391830590650754805185431544476871681845928856407653893741046437367685788321978694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G031082P03AtanPositive.hi) = N3.frac (1606040588890) 1099511627776 := root129_rup_cert (1606040588890 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P03AtanValue.lo = N3.frac (200755073611) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G031082P03AtanValue.hi = N3.frac (803020294445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606040588888 : Int) * 137438953472 = (200755073611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P03AtanPositive.lo) = q11EdgeS002G031082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606040588890 : Int) * 549755813888 = (803020294445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P03AtanPositive.hi) = q11EdgeS002G031082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P03 : EV := ⟨⟨((-514700388561 : Rat) / 1099511627776), ((-257350194277 : Rat) / 549755813888)⟩, ⟨((629963272237 : Rat) / 1099511627776), ((1259926544481 : Rat) / 2199023255552)⟩, ⟨((200755073611 : Rat) / 137438953472), ((803020294445 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G031082P03AtU_exact : edge q11EdgeS002G031082P03U q11EdgeS002G031082Y = q11EdgeS002G031082P03 := by
  refine q11Edge082_exact q11EdgeS002G031082P03U q11EdgeS002G031082Y q11EdgeS002G031082P03LogArgument q11EdgeS002G031082P03AtanArgument q11EdgeS002G031082P03LogValue q11EdgeS002G031082P03AtanValue q11EdgeS002G031082P03
    q11EdgeS002G031082P03LogArgument_exact q11EdgeS002G031082P03AtanArgument_exact q11EdgeS002G031082P03LogValue_exact q11EdgeS002G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P03U = N3.frac (3551405521250053311) (2014698759997351250) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (2014698759997351250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014698759997351249 rfl
  have hInt18 : (0 : Int) * 2014698759997351250 ≤ (3551405521250053311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3551405521250053311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P03LogValue.lo = N3.frac (629963272237) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G031082P03LogValue.hi = N3.frac (1259926544481) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (629963272237 : Int) * (1099511627776 : Int) = (629963272237 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) = N3.frac (629963272237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1259926544481 : Int) * (2199023255552 : Int) = (1259926544481 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) = N3.frac (1259926544481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P03AtanValue.lo = N3.frac (200755073611) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G031082P03AtanValue.hi = N3.frac (803020294445) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((629963272237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469548355539 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-469548355539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3551405521250053311 : Int) * (-469548355539 : Int) * (2215184713082976426335928320000 : Int) = (-1667556622355087651796132139629 : Int) * 2014698759997351250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1667556622355087651796132139629) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1730613057096075333074944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (200755073611 : Int) * (1730613057096075333074944 : Int) = (492648740431084614309375 : Int) * 1611759007997881 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.lo) = N3.frac (492648740431084614309375) (1730613057096075333074944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1730613057096075333074944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2215184713082976426335928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1667556622355087651796132139629 : Int) * 1730613057096075333074944 + (492648740431084614309375 : Int) * 2215184713082976426335928320000) * (2215184713082976426335928320000 : Int) = (-1036966234603299345480132139629 : Int) * 2215184713082976426335928320000 * 1730613057096075333074944 := rfl
  have hBridge57 : ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.lo)) = N3.frac (-1036966234603299345480132139629) (2215184713082976426335928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1259926544481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939096711071 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-939096711071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2014698759997351250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3551405521250053311 : Int) * (-939096711071 : Int) * (4430369426165952852671856640000 : Int) = (-3335113244685315464943513906081 : Int) * 2014698759997351250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3335113244685315464943513906081) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (803020294445 : Int) * (6922452228384301332299776 : Int) = (1970594961726792436265625 : Int) * 1611759007997881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.hi) = N3.frac (1970594961726792436265625) (6922452228384301332299776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6922452228384301332299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3335113244685315464943513906081 : Int) * 6922452228384301332299776 + (1970594961726792436265625 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (-2073932469180168305733513906081 : Int) * 4430369426165952852671856640000 * 6922452228384301332299776 := rfl
  have hBridge77 : ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.hi)) = N3.frac (-2073932469180168305733513906081) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2215184713082976426335928320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-514700388561 : Int) * 2215184713082976426335928320000 ≤ (-1036966234603299345480132139629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772105900450022707588440784896 rfl
  have hInt80 : (-1036966234603299345480132139629 : Int) * 1099511627776 < ((-514700388561 : Int)+1) * 2215184713082976426335928320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443078812632953718747487535103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.lo))) = N3.frac (-514700388561) 1099511627776 := root129_rdn_cert (-514700388561 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-514700388554 : Int)-1) * 4430369426165952852671856640000 < (-2073932469180168305733513906081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4022511127315373969804460294143 rfl
  have hInt84 : (-2073932469180168305733513906081 : Int) * 1099511627776 ≤ (-514700388554 : Int) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407858298850578882867396345856 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.hi))) = N3.frac (-514700388554) 1099511627776 := root129_rup_cert (-514700388554 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P03.g.lo = N3.frac (-514700388561) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-514700388561 : Int) * 1099511627776 = (-514700388561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.lo))) = q11EdgeS002G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P03.g.hi = N3.frac (-257350194277) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-514700388554 : Int) * 549755813888 = (-257350194277 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P03AtanValue.hi))) = q11EdgeS002G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P03.l.lo = N3.frac (629963272237) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (629963272237 : Int) * 1099511627776 = (629963272237 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.lo) = q11EdgeS002G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P03.l.hi = N3.frac (1259926544481) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1259926544481 : Int) * 2199023255552 = (1259926544481 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P03LogValue.hi) = q11EdgeS002G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P03.a.lo = N3.frac (200755073611) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200755073611 : Int) * 137438953472 = (200755073611 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G031082P03AtanValue.lo = q11EdgeS002G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P03.a.hi = N3.frac (803020294445) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803020294445 : Int) * 549755813888 = (803020294445 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G031082P03AtanValue.hi = q11EdgeS002G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P03_exact : edge (q11EdgeS002G031082X - pinnedEdge 3) q11EdgeS002G031082Y = q11EdgeS002G031082P03 := by
  rw [q11EdgeS002G031082P03U_exact]
  exact q11EdgeS002G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
