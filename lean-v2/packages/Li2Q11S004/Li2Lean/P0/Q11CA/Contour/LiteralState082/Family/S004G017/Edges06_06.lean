/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P06U : Rat := ((390764648250006507561 : Rat) / 354871197835153445000)
def q11EdgeS004G017082P06LogArgument : Rat := ((222134134874241370450976510878848350168721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082P06AtanArgument : Rat := ((130254882750002169187 : Rat) / 87836416487500000000)
theorem q11EdgeS004G017082P06U_exact : q11EdgeS004G017082X - pinnedEdge 6 = q11EdgeS004G017082P06U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (32 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (390764648250006507561 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 6) = N3.frac (390764648250006507561) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P06U = N3.frac (390764648250006507561) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (390764648250006507561 : Int) * 354871197835153445000 = (390764648250006507561 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 6) = q11EdgeS004G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P06LogArgument_exact : q11EdgeS004G017082P06U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P06LogArgument := by
  have hBridge1 : q11EdgeS004G017082P06U = N3.frac (390764648250006507561) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (390764648250006507561 : Int) * (390764648250006507561 : Int) * (125933567052956615109128606695368025000000 : Int) = (152697010321951313912070260878848350168721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082P06U * q11EdgeS004G017082P06U) = N3.frac (152697010321951313912070260878848350168721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06U ^ 2) = (q11EdgeS004G017082P06U * q11EdgeS004G017082P06U) := pow_two q11EdgeS004G017082P06U
  have hBridge8 : (q11EdgeS004G017082P06U ^ 2) = N3.frac (152697010321951313912070260878848350168721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((152697010321951313912070260878848350168721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P06U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P06LogArgument = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 = (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P06U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P06AtanArgument_exact : q11EdgeS004G017082P06U / q11EdgeS004G017082Y = q11EdgeS004G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P06U = N3.frac (390764648250006507561) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (390764648250006507561 : Int) * 70974239567030689 * (87836416487500000000 : Int) = (130254882750002169187 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P06U / q11EdgeS004G017082Y) = N3.frac (130254882750002169187) (87836416487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P06AtanArgument = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hInt10 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (130254882750002169187 : Int) * 87836416487500000000 = (130254882750002169187 : Int) * 87836416487500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P06U / q11EdgeS004G017082Y) = q11EdgeS004G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P06LogK : Int := 1
def q11EdgeS004G017082P06LogDown : Rat := ((969713913199 : Rat) / 1099511627776)
def q11EdgeS004G017082P06LogUp : Rat := ((60607119575 : Rat) / 68719476736)
def q11EdgeS004G017082P06LogY : Rat := ((-129797714577 : Rat) / 2069225540975)
theorem q11EdgeS004G017082P06LogK_exact : logRed q11EdgeS004G017082P06LogArgument = q11EdgeS004G017082P06LogK := by
  have hBridge1 : q11EdgeS004G017082P06LogArgument = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (40603152102827039854203775436413334781681 : Int) * 222134134874241370450976510878848350168721 + (-71619872894857117370020506065780460689522 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P06LogArgument.num = (222134134874241370450976510878848350168721 : Int) ∧ q11EdgeS004G017082P06LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (40603152102827039854203775436413334781681) (-71619872894857117370020506065780460689522) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 222134134874241370450976510878848350168721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (222134134874241370450976510878848350168721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 222134134874241370450976510878848350168721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222134134874241370450976510878848350168721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (222134134874241370450976510878848350168721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (251867134105913230218257213390736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251867134105913230218257213390736049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (222134134874241370450976510878848350168721 : Int) * 3 ≤ (4 : Int) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341066131800928809520099320926399149493837 rfl
  have hBridge42 : (q11EdgeS004G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (251867134105913230218257213390736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251867134105913230218257213390736049999999 rfl
  have hInt45 : (2 : Int) * 251867134105913230218257213390736050000000 ≤ (222134134874241370450976510878848350168721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162668136410897650916415105855072950506163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 222134134874241370450976510878848350168721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G017082P06LogDown_exact : rdn (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK) = q11EdgeS004G017082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogArgument = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222134134874241370450976510878848350168721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK) = N3.frac (222134134874241370450976510878848350168721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251867134105913230218257213390736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (969713913199 : Int) * 251867134105913230218257213390736050000000 ≤ (222134134874241370450976510878848350168721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128223677181431434103683361842346999994496 rfl
  have hInt18 : (222134134874241370450976510878848350168721 : Int) * 1099511627776 < ((969713913199 : Int)+1) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123643456924481796114573851548389050005503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK)) = N3.frac (969713913199) 1099511627776 := root129_rdn_cert (969713913199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P06LogDown = N3.frac (969713913199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969713913199 : Int) * 1099511627776 = (969713913199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK)) = q11EdgeS004G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P06LogUp_exact : rup (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK) = q11EdgeS004G017082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogArgument = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251867134105913230218257213390736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222134134874241370450976510878848350168721 : Int) * 1 * (251867134105913230218257213390736050000000 : Int) = (222134134874241370450976510878848350168721 : Int) * 125933567052956615109128606695368025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK) = N3.frac (222134134874241370450976510878848350168721) (251867134105913230218257213390736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (251867134105913230218257213390736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((969713913200 : Int)-1) * 251867134105913230218257213390736050000000 < (222134134874241370450976510878848350168721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128223677181431434103683361842346999994495 rfl
  have hInt18 : (222134134874241370450976510878848350168721 : Int) * 1099511627776 ≤ (969713913200 : Int) * 251867134105913230218257213390736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123643456924481796114573851548389050005504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK)) = N3.frac (969713913200) 1099511627776 := root129_rup_cert (969713913200 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P06LogUp = N3.frac (60607119575) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969713913200 : Int) * 68719476736 = (60607119575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P06LogArgument / pow2z q11EdgeS004G017082P06LogK)) = q11EdgeS004G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P06LogY_exact : logCoordinate q11EdgeS004G017082P06LogDown = q11EdgeS004G017082P06LogY := by
  have hBridge1 : q11EdgeS004G017082P06LogDown = N3.frac (969713913199) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((969713913199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-129797714577 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P06LogDown - (1 : Rat)) = N3.frac (-129797714577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((969713913199 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2069225540975 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P06LogDown + (1 : Rat)) = N3.frac (2069225540975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-129797714577 : Int) * 1099511627776 * (2069225540975 : Int) = (-129797714577 : Int) * 1099511627776 * (2069225540975 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P06LogDown - (1 : Rat)) / (q11EdgeS004G017082P06LogDown + (1 : Rat))) = N3.frac (-129797714577) (2069225540975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P06LogDown = ((q11EdgeS004G017082P06LogDown - (1 : Rat)) / (q11EdgeS004G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P06LogDown = N3.frac (-129797714577) (2069225540975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt23 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-129797714577 : Int) * 2069225540975 = (-129797714577 : Int) * 2069225540975 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P06LogDown = q11EdgeS004G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P06LogH0 : Rat := ((110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668 : Rat) / 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125)
def q11EdgeS004G017082P06LogH1 : Rat := ((25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301 : Rat) / 77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375)
def q11EdgeS004G017082P06LogH2 : Rat := ((1212244805416543962986893456188168368469654933761289424421608242435347969248 : Rat) / 6044184425327639664174210875467352781014917737808977353060698420507080078125)
def q11EdgeS004G017082P06LogH3 : Rat := ((202281117714536992542438852559277654517223281239287 : Rat) / 1411633794051201497960097818207470487656522717578125)
def q11EdgeS004G017082P06LogH4 : Rat := ((47250264754040806668057236 : Rat) / 423887739602904858991111875)
def q11EdgeS004G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P06LogP1 : Rat := ((16847446709412358288929 : Rat) / 4281694339423281403950625)
def q11EdgeS004G017082P06LogP2 : Rat := ((283836460626489299276661543727770452643967041 : Rat) / 18332906416249370103377893742954162177357437890625)
def q11EdgeS004G017082P06LogP3 : Rat := ((4781919644592997540561910212205338255859082009632268142061431189089 : Rat) / 78495901627631683950314426954121464688505425166350355234554524941650390625)
def q11EdgeS004G017082P06LogP4 : Rat := ((80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681 : Rat) / 336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625)
def q11EdgeS004G017082P06LogP5 : Rat := ((1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649 : Rat) / 1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625)
def q11EdgeS004G017082P06LogP6 : Rat := ((22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921 : Rat) / 6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625)
theorem q11EdgeS004G017082P06LogH6_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 6 0 = q11EdgeS004G017082P06LogH6 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P06LogH5_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 5 1 = q11EdgeS004G017082P06LogH5 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4281694339423281403950625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH6)) = q11EdgeS004G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 5 0 q11EdgeS004G017082P06LogH6 q11EdgeS004G017082P06LogH5 q11EdgeS004G017082P06LogH6_exact hBridge32
theorem q11EdgeS004G017082P06LogH4_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 4 2 = q11EdgeS004G017082P06LogH4 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH4 = N3.frac (47250264754040806668057236) (423887739602904858991111875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47098637733656095443456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (1 : Int) * (47098637733656095443456875 : Int) = (16847446709412358288929 : Int) * 4281694339423281403950625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH5) = N3.frac (16847446709412358288929) (47098637733656095443456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47098637733656095443456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (423887739602904858991111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47098637733656095443456875 + (16847446709412358288929 : Int) * 9) * (423887739602904858991111875 : Int) = (47250264754040806668057236 : Int) * 9 * 47098637733656095443456875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH5)) = N3.frac (47250264754040806668057236) (423887739602904858991111875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423887739602904858991111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423887739602904858991111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47250264754040806668057236 : Int) * 423887739602904858991111875 = (47250264754040806668057236 : Int) * 423887739602904858991111875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH5)) = q11EdgeS004G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 4 1 q11EdgeS004G017082P06LogH5 q11EdgeS004G017082P06LogH4 q11EdgeS004G017082P06LogH5_exact hBridge32
theorem q11EdgeS004G017082P06LogH3_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 3 3 = q11EdgeS004G017082P06LogH3 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH3 = N3.frac (202281117714536992542438852559277654517223281239287) (1411633794051201497960097818207470487656522717578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH4 = N3.frac (47250264754040806668057236) (423887739602904858991111875) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423887739602904858991111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201661970578743071137156831172495783950931816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (47250264754040806668057236 : Int) * (201661970578743071137156831172495783950931816796875 : Int) = (88449590827703057897431626683124366613066348916 : Int) * 4281694339423281403950625 * 423887739602904858991111875 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH4) = N3.frac (88449590827703057897431626683124366613066348916) (201661970578743071137156831172495783950931816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201661970578743071137156831172495783950931816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1411633794051201497960097818207470487656522717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201661970578743071137156831172495783950931816796875 + (88449590827703057897431626683124366613066348916 : Int) * 7) * (1411633794051201497960097818207470487656522717578125 : Int) = (202281117714536992542438852559277654517223281239287 : Int) * 7 * 201661970578743071137156831172495783950931816796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH4)) = N3.frac (202281117714536992542438852559277654517223281239287) (1411633794051201497960097818207470487656522717578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1411633794051201497960097818207470487656522717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1411633794051201497960097818207470487656522717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202281117714536992542438852559277654517223281239287 : Int) * 1411633794051201497960097818207470487656522717578125 = (202281117714536992542438852559277654517223281239287 : Int) * 1411633794051201497960097818207470487656522717578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH4)) = q11EdgeS004G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 3 2 q11EdgeS004G017082P06LogH4 q11EdgeS004G017082P06LogH3 q11EdgeS004G017082P06LogH4_exact hBridge32
theorem q11EdgeS004G017082P06LogH2_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 2 4 = q11EdgeS004G017082P06LogH2 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH2 = N3.frac (1212244805416543962986893456188168368469654933761289424421608242435347969248) (6044184425327639664174210875467352781014917737808977353060698420507080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH3 = N3.frac (202281117714536992542438852559277654517223281239287) (1411633794051201497960097818207470487656522717578125) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1411633794051201497960097818207470487656522717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (202281117714536992542438852559277654517223281239287 : Int) * (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) = (3407920351016030152051281094697812266671386199493953809468558333931953623 : Int) * 4281694339423281403950625 * 1411633794051201497960097818207470487656522717578125 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH3) = N3.frac (3407920351016030152051281094697812266671386199493953809468558333931953623) (6044184425327639664174210875467352781014917737808977353060698420507080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6044184425327639664174210875467352781014917737808977353060698420507080078125 + (3407920351016030152051281094697812266671386199493953809468558333931953623 : Int) * 5) * (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) = (1212244805416543962986893456188168368469654933761289424421608242435347969248 : Int) * 5 * 6044184425327639664174210875467352781014917737808977353060698420507080078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH3)) = N3.frac (1212244805416543962986893456188168368469654933761289424421608242435347969248) (6044184425327639664174210875467352781014917737808977353060698420507080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1212244805416543962986893456188168368469654933761289424421608242435347969248 : Int) * 6044184425327639664174210875467352781014917737808977353060698420507080078125 = (1212244805416543962986893456188168368469654933761289424421608242435347969248 : Int) * 6044184425327639664174210875467352781014917737808977353060698420507080078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH3)) = q11EdgeS004G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 2 3 q11EdgeS004G017082P06LogH3 q11EdgeS004G017082P06LogH2 q11EdgeS004G017082P06LogH3_exact hBridge32
theorem q11EdgeS004G017082P06LogH1_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 1 5 = q11EdgeS004G017082P06LogH1 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH1 = N3.frac (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301) (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH2 = N3.frac (1212244805416543962986893456188168368469654933761289424421608242435347969248) (6044184425327639664174210875467352781014917737808977353060698420507080078125) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6044184425327639664174210875467352781014917737808977353060698420507080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (1212244805416543962986893456188168368469654933761289424421608242435347969248 : Int) * (25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125 : Int) = (20423229758017178157101990588276972957758967515238957007813196153695914930122053901337820190855392 : Int) * 4281694339423281403950625 * 6044184425327639664174210875467352781014917737808977353060698420507080078125 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH2) = N3.frac (20423229758017178157101990588276972957758967515238957007813196153695914930122053901337820190855392) (25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125 + (20423229758017178157101990588276972957758967515238957007813196153695914930122053901337820190855392 : Int) * 3) * (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 : Int) = (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301 : Int) * 3 * 25879350240355713839615764686337994653328768531862482977420873004974824147772937497271642608642578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH2)) = N3.frac (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301) (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301 : Int) * 77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 = (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301 : Int) * 77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH2)) = q11EdgeS004G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 1 4 q11EdgeS004G017082P06LogH2 q11EdgeS004G017082P06LogH1 q11EdgeS004G017082P06LogH2_exact hBridge32
theorem q11EdgeS004G017082P06LogH0_exact : hsum (q11EdgeS004G017082P06LogY ^ 2) 0 6 = q11EdgeS004G017082P06LogH0 := by
  have hBridge1 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt2 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge6 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge8 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P06LogH0 = N3.frac (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668) (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P06LogH1 = N3.frac (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301) (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375) := rfl
  have hInt19 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16847446709412358288929 : Int) * (25940619929629765374087070658102825572202045434408199848444312593435911892563303658975656069215144301 : Int) * (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) = (145677737291185877296015006292143729640677865119760760900431304921093560893450143622871760377015068512136435434978061914543 : Int) * 4281694339423281403950625 * 77638050721067141518847294059013983959986305595587448932262619014924472443318812491814927825927734375 := rfl
  have hBridge23 : ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH1) = N3.frac (145677737291185877296015006292143729640677865119760760900431304921093560893450143622871760377015068512136435434978061914543) (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 + (145677737291185877296015006292143729640677865119760760900431304921093560893450143622871760377015068512136435434978061914543 : Int) * 1) * (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) = (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668 : Int) * 1 * 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH1)) = N3.frac (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668) (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668 : Int) * 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 = (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668 : Int) * 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P06LogY ^ 2) * q11EdgeS004G017082P06LogH1)) = q11EdgeS004G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 0 5 q11EdgeS004G017082P06LogH1 q11EdgeS004G017082P06LogH0 q11EdgeS004G017082P06LogH1_exact hBridge32
theorem q11EdgeS004G017082P06LogP0_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P06LogP0 := by
  have hBridge1 : q11EdgeS004G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P06LogP1_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P06LogP1 := by
  have hBridge1 : q11EdgeS004G017082P06LogP1 = N3.frac (16847446709412358288929) (4281694339423281403950625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16847446709412358288929 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 1 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP0 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16847446709412358288929 : Int) * 4281694339423281403950625 = (16847446709412358288929 : Int) * 4281694339423281403950625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP0 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 0 q11EdgeS004G017082P06LogP0 q11EdgeS004G017082P06LogP1 q11EdgeS004G017082P06LogP0_exact hBridge19
theorem q11EdgeS004G017082P06LogP2_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P06LogP2 := by
  have hBridge1 : q11EdgeS004G017082P06LogP2 = N3.frac (283836460626489299276661543727770452643967041) (18332906416249370103377893742954162177357437890625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP1 = N3.frac (16847446709412358288929) (4281694339423281403950625) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18332906416249370103377893742954162177357437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16847446709412358288929 : Int) * (16847446709412358288929 : Int) * (18332906416249370103377893742954162177357437890625 : Int) = (283836460626489299276661543727770452643967041 : Int) * 4281694339423281403950625 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP1 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (283836460626489299276661543727770452643967041) (18332906416249370103377893742954162177357437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18332906416249370103377893742954162177357437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18332906416249370103377893742954162177357437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283836460626489299276661543727770452643967041 : Int) * 18332906416249370103377893742954162177357437890625 = (283836460626489299276661543727770452643967041 : Int) * 18332906416249370103377893742954162177357437890625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP1 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 1 q11EdgeS004G017082P06LogP1 q11EdgeS004G017082P06LogP2 q11EdgeS004G017082P06LogP1_exact hBridge19
theorem q11EdgeS004G017082P06LogP3_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P06LogP3 := by
  have hBridge1 : q11EdgeS004G017082P06LogP3 = N3.frac (4781919644592997540561910212205338255859082009632268142061431189089) (78495901627631683950314426954121464688505425166350355234554524941650390625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP2 = N3.frac (283836460626489299276661543727770452643967041) (18332906416249370103377893742954162177357437890625) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (18332906416249370103377893742954162177357437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78495901627631683950314426954121464688505425166350355234554524941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283836460626489299276661543727770452643967041 : Int) * (16847446709412358288929 : Int) * (78495901627631683950314426954121464688505425166350355234554524941650390625 : Int) = (4781919644592997540561910212205338255859082009632268142061431189089 : Int) * 18332906416249370103377893742954162177357437890625 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP2 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (4781919644592997540561910212205338255859082009632268142061431189089) (78495901627631683950314426954121464688505425166350355234554524941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78495901627631683950314426954121464688505425166350355234554524941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78495901627631683950314426954121464688505425166350355234554524941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4781919644592997540561910212205338255859082009632268142061431189089 : Int) * 78495901627631683950314426954121464688505425166350355234554524941650390625 = (4781919644592997540561910212205338255859082009632268142061431189089 : Int) * 78495901627631683950314426954121464688505425166350355234554524941650390625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP2 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 2 q11EdgeS004G017082P06LogP2 q11EdgeS004G017082P06LogP3 q11EdgeS004G017082P06LogP2_exact hBridge19
theorem q11EdgeS004G017082P06LogP4_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P06LogP4 := by
  have hBridge1 : q11EdgeS004G017082P06LogP4 = N3.frac (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681) (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP3 = N3.frac (4781919644592997540561910212205338255859082009632268142061431189089) (78495901627631683950314426954121464688505425166350355234554524941650390625) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (78495901627631683950314426954121464688505425166350355234554524941650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4781919644592997540561910212205338255859082009632268142061431189089 : Int) * (16847446709412358288929 : Int) * (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 : Int) = (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681 : Int) * 78495901627631683950314426954121464688505425166350355234554524941650390625 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP3 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681) (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681 : Int) * 336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 = (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681 : Int) * 336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP3 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 3 q11EdgeS004G017082P06LogP3 q11EdgeS004G017082P06LogP4 q11EdgeS004G017082P06LogP3_exact hBridge19
theorem q11EdgeS004G017082P06LogP5_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P06LogP5 := by
  have hBridge1 : q11EdgeS004G017082P06LogP5 = N3.frac (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649) (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP4 = N3.frac (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681) (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80563136380972610261625188487813532199201615745725978476615052150013199418038613894295681 : Int) * (16847446709412358288929 : Int) * (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 : Int) = (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649 : Int) * 336095457666957322592412528393999930562711279634577701005465883181491222698349837626904449462890625 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP4 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649) (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649 : Int) * 1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 = (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649 : Int) * 1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP4 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 4 q11EdgeS004G017082P06LogP4 q11EdgeS004G017082P06LogP5 q11EdgeS004G017082P06LogP4_exact hBridge19
theorem q11EdgeS004G017082P06LogP6_exact : (q11EdgeS004G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P06LogP6 := by
  have hBridge1 : q11EdgeS004G017082P06LogP6 = N3.frac (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921) (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625) := rfl
  have hBridge2 : q11EdgeS004G017082P06LogP5 = N3.frac (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649) (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625) := rfl
  have hBridge3 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hInt4 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge8 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge10 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge9.trans hBridge8
  have hInt11 : (1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1357283146921556050040168445820817329410666690728888141550452802634124515786380906425160706139066481290754815649 : Int) * (16847446709412358288929 : Int) * (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 : Int) = (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921 : Int) * 1439058018598488272681227073869957541219555757697850524969564666872554814525729517984034033992327499948342857456207275390625 * 4281694339423281403950625 := rfl
  have hBridge15 : (q11EdgeS004G017082P06LogP5 * (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921) (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921 : Int) * 6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 = (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921 : Int) * 6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 := rfl
  have hBridge19 : (q11EdgeS004G017082P06LogP5 * (q11EdgeS004G017082P06LogY ^ 2)) = q11EdgeS004G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06LogY ^ 2) 5 q11EdgeS004G017082P06LogP5 q11EdgeS004G017082P06LogP6 q11EdgeS004G017082P06LogP5_exact hBridge19
def q11EdgeS004G017082P06LogPositive : QI := ⟨((312001206357 : Rat) / 549755813888), ((624002412717 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P06LogPositive_exact : logPos q11EdgeS004G017082P06LogArgument q11EdgeS004G017082P06LogK = q11EdgeS004G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P06LogArgument q11EdgeS004G017082P06LogK q11EdgeS004G017082P06LogDown q11EdgeS004G017082P06LogUp q11EdgeS004G017082P06LogY q11EdgeS004G017082P06LogH0 q11EdgeS004G017082P06LogP6 q11EdgeS004G017082P06LogPositive
    q11EdgeS004G017082P06LogDown_exact q11EdgeS004G017082P06LogUp_exact q11EdgeS004G017082P06LogY_exact q11EdgeS004G017082P06LogH0_exact q11EdgeS004G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06LogDown = N3.frac (969713913199) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G017082P06LogUp = N3.frac (60607119575) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G017082P06LogY = N3.frac (-129797714577) (2069225540975) := rfl
  have hBridge7 : q11EdgeS004G017082P06LogH0 = N3.frac (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668) (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125) := rfl
  have hBridge8 : q11EdgeS004G017082P06LogP6 = N3.frac (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921) (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (969713913199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969713913198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2069225540975 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069225540974 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-129797714577 : Int) * 1 < (0 : Int) * 2069225540975 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129797714576 rfl
  have hBridge16 : q11EdgeS004G017082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P06LogY) = N3.frac (129797714577) (2069225540975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-129797714577) (2069225540975))
  have hInt18 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-129797714577 : Int) * (110953145169374782873750499694278874403546471207854251183556910654107814279374623028393492377786232564534536459562938266992668 : Int) * (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) = (-14401464668114954388988415184829135099672355986392614535739384324717776450419592257896389890496122469531596496237350363346585341215721436 : Int) * 2069225540975 * 110807467432083596996454484687986730673905793342734490422656479349186720718481172884770620617409217496022400024127960205078125 := rfl
  have hBridge22 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0) = N3.frac (-14401464668114954388988415184829135099672355986392614535739384324717776450419592257896389890496122469531596496237350363346585341215721436) (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14401464668114954388988415184829135099672355986392614535739384324717776450419592257896389890496122469531596496237350363346585341215721436 : Int) * (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) = (-28802929336229908777976830369658270199344711972785229071478768649435552900839184515792779780992244939063192992474700726693170682431442872 : Int) * 1 * 229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) = N3.frac (-28802929336229908777976830369658270199344711972785229071478768649435552900839184515792779780992244939063192992474700726693170682431442872) (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12749753692914655005858534237776019533420962068960606499070622464544678681817185060339945211843357544051536339441550625835128277076777003819523751735687255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129797714577 : Int) * (22866755487344419912465016566930305482107514923100381196143401369078491071400861678328613372893647017531488131178079196268888472649921 : Int) * (12749753692914655005858534237776019533420962068960606499070622464544678681817185060339945211843357544051536339441550625835128277076777003819523751735687255859375 : Int) = (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 2069225540975 * 6161606572334830449575871052432276308216982798525214545007277593897561803614246082530015206257599506504436834178899953318138931627333164215087890625 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) = N3.frac (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417) (12749753692914655005858534237776019533420962068960606499070622464544678681817185060339945211843357544051536339441550625835128277076777003819523751735687255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2069225540975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-129797714577 : Int) * (-129797714577 : Int) * (4281694339423281403950625 : Int) = (16847446709412358288929 : Int) * 2069225540975 * 2069225540975 := rfl
  have hBridge37 : (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) = N3.frac (16847446709412358288929) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P06LogY ^ 2) = (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogY) := pow_two q11EdgeS004G017082P06LogY
  have hBridge39 : (q11EdgeS004G017082P06LogY ^ 2) = N3.frac (16847446709412358288929) (4281694339423281403950625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4281694339423281403950625 - (16847446709412358288929 : Int) * 1) * (4281694339423281403950625 : Int) = (4264846892713869045661696 : Int) * 1 * 4281694339423281403950625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2)) = N3.frac (4264846892713869045661696) (4281694339423281403950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12749753692914655005858534237776019533420962068960606499070622464544678681817185060339945211843357544051536339441550625835128277076777003819523751735687255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4281694339423281403950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12699586450960516483896488180849924348827284674359051041682954562600154772671937296884704235379242850517779208748790276139648795748713103360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4264846892713869045661696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 4281694339423281403950625 * (12699586450960516483896488180849924348827284674359051041682954562600154772671937296884704235379242850517779208748790276139648795748713103360000000000000000000000 : Int) = (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 12749753692914655005858534237776019533420962068960606499070622464544678681817185060339945211843357544051536339441550625835128277076777003819523751735687255859375 * (4264846892713869045661696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))) = N3.frac (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417) (12699586450960516483896488180849924348827284674359051041682954562600154772671937296884704235379242850517779208748790276139648795748713103360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12699586450960516483896488180849924348827284674359051041682954562600154772671937296884704235379242850517779208748790276139648795748713103360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * (6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 : Int) = (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 1 * 12699586450960516483896488180849924348827284674359051041682954562600154772671937296884704235379242850517779208748790276139648795748713103360000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2)))) = N3.frac (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417) (6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G017082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G017082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((60607119575 : Int) * 1099511627776 - (969713913199 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (969713913199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (969713913199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (969713913199 : Int) = (1 : Int) * 1099511627776 * (969713913199 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) / q11EdgeS004G017082P06LogDown) = N3.frac (1) (969713913199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28802929336229908777976830369658270199344711972785229071478768649435552900839184515792779780992244939063192992474700726693170682431442872 : Int) * 6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 - (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875) * (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Int) = (-12284008368067772620681443051033663714114852557302387548212090028355202779821115961517602743807031869738057828593955641972385611754763203811944547411604040078713 : Int) * 229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 * 6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) = N3.frac (-12284008368067772620681443051033663714114852557302387548212090028355202779821115961517602743807031869738057828593955641972385611754763203811944547411604040078713) (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12284008368067772620681443051033663714114852557302387548212090028355202779821115961517602743807031869738057828593955641972385611754763203811944547411604040078713 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000) * (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Int) = (55496647211188571387505486851880859677165852716981958804015739618990281790303506751336559442158589840578451828436025006382766720665498845832035258420072727947911 : Int) * 97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogK : Rat) * L2.lo)) = N3.frac (55496647211188571387505486851880859677165852716981958804015739618990281790303506751336559442158589840578451828436025006382766720665498845832035258420072727947911) (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28802929336229908777976830369658270199344711972785229071478768649435552900839184515792779780992244939063192992474700726693170682431442872 : Int) * 6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 + (2968052602048379551491769544851996208018009602415351382416919064065601017595531971675554544987034864158139411560715458276410749318059916799598417 : Int) * 229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875) * (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) = (-61420041840338406023306499804717388838064355579095902967581678177663121693569713705031304007111521313290361139600697856392547708593241451804327755830833062237347 : Int) * 229285641741222875066412416235464196862334341545806329530612309877909808104985445642841988785845076576158385600644031507976055145263671875 * 6349793225480258241948244090424962174413642337179525520841477281300077386335968648442352117689621425258889604374395138069824397874356551680000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) = N3.frac (-61420041840338406023306499804717388838064355579095902967581678177663121693569713705031304007111521313290361139600697856392547708593241451804327755830833062237347) (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (969713913199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61420041840338406023306499804717388838064355579095902967581678177663121693569713705031304007111521313290361139600697856392547708593241451804327755830833062237347 : Int) * 969713913199 + (1 : Int) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000) * (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) = (-61420041839834201564953386336067233238305170600713755480269328854765826895858025831163247316632421389664989823572683305623434911478693883164327755830833062237347 : Int) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 * 969713913199 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) / q11EdgeS004G017082P06LogDown)) = N3.frac (-61420041839834201564953386336067233238305170600713755480269328854765826895858025831163247316632421389664989823572683305623434911478693883164327755830833062237347) (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-61420041839834201564953386336067233238305170600713755480269328854765826895858025831163247316632421389664989823572683305623434911478693883164327755830833062237347 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000) * (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Int) = (277483236056447518476470197256867363602728370565670698368299669841924419419869881483767669571943556747847619574639320785897261250159444790686947751963876232375133 : Int) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) / q11EdgeS004G017082P06LogDown)) + ((q11EdgeS004G017082P06LogK : Rat) * L2.hi)) = N3.frac (277483236056447518476470197256867363602728370565670698368299669841924419419869881483767669571943556747847619574639320785897261250159444790686947751963876232375133) (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (624002412714 : Int) * 97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 ≤ (55496647211188571387505486851880859677165852716981958804015739618990281790303506751336559442158589840578451828436025006382766720665498845832035258420072727947911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90079154951217260991970581801840930967005568819302582149489091669784995687409693423319483869406065138286720359548336766132102293186617155870975098312431748775936 rfl
  have hInt115 : (55496647211188571387505486851880859677165852716981958804015739618990281790303506751336559442158589840578451828436025006382766720665498845832035258420072727947911 : Int) * 1099511627776 < ((624002412714 : Int)+1) * 97786815672395976926002958992544417485970091992564693020958750132021191749573917186012222612420169948986899907365685126275295727265090895872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7707660721178715934032377190703486518964523173262110871469658462236196062164223762692738743014104810700179547817348360143193434078473740001024901687568251224063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogK : Rat) * L2.lo))) = N3.frac (624002412714) 1099511627776 := root129_rdn_cert (624002412714 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((624002412717 : Int)-1) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 < (277483236056447518476470197256867363602728370565670698368299669841924419419869881483767669571943556747847619574639320785897261250159444790686947751963876232375133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27408848191025093135419114154944099552513579145142955792659097825891043059571108370372239268044072551558232886231000664026765622739904457105457009380515494494207 rfl
  have hInt119 : (277483236056447518476470197256867363602728370565670698368299669841924419419869881483767669571943556747847619574639320785897261250159444790686947751963876232375133 : Int) * 1099511627776 ≤ (624002412717 : Int) * 488934078361979884630014794962722087429850459962823465104793750660105958747869585930061113062100849744934499536828425631376478636325454479360000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461525230170954791494595680807777987877336880817680509312134652834214915688298477559688873794056777193376266650597424967349713013585550022254542990619484505505792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) / q11EdgeS004G017082P06LogDown)) + ((q11EdgeS004G017082P06LogK : Rat) * L2.hi))) = N3.frac (624002412717) 1099511627776 := root129_rup_cert (624002412717 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P06LogPositive.lo = N3.frac (312001206357) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G017082P06LogPositive.hi = N3.frac (624002412717) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (624002412714 : Int) * 549755813888 = (312001206357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogK : Rat) * L2.lo))) = q11EdgeS004G017082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (624002412717 : Int) * 1099511627776 = (624002412717 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P06LogY * q11EdgeS004G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P06LogY) * q11EdgeS004G017082P06LogP6) / ((1 : Rat) - (q11EdgeS004G017082P06LogY ^ 2))))) + ((q11EdgeS004G017082P06LogUp - q11EdgeS004G017082P06LogDown) / q11EdgeS004G017082P06LogDown)) + ((q11EdgeS004G017082P06LogK : Rat) * L2.hi))) = q11EdgeS004G017082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P06LogValue : QI := ⟨((312001206357 : Rat) / 549755813888), ((624002412717 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P06LogValue_exact : logI q11EdgeS004G017082P06LogArgument = q11EdgeS004G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P06LogArgument q11EdgeS004G017082P06LogK q11EdgeS004G017082P06LogPositive q11EdgeS004G017082P06LogValue q11EdgeS004G017082P06LogK_exact q11EdgeS004G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06LogArgument = N3.frac (222134134874241370450976510878848350168721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (222134134874241370450976510878848350168721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222134134874241370450976510878848350168720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P06LogPositive.lo = N3.frac (312001206357) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G017082P06LogPositive.hi = N3.frac (624002412717) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P06LogValue.lo = N3.frac (312001206357) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G017082P06LogValue.hi = N3.frac (624002412717) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (312001206357 : Int) * 549755813888 = (312001206357 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G017082P06LogPositive.lo = q11EdgeS004G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (624002412717 : Int) * 1099511627776 = (624002412717 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P06LogPositive.hi = q11EdgeS004G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P06AtanMagnitude : Rat := ((130254882750002169187 : Rat) / 87836416487500000000)
def q11EdgeS004G017082P06AtanReduced : Rat := ((87836416487500000000 : Rat) / 130254882750002169187)
def q11EdgeS004G017082P06AtanRatio : Rat := ((-39418982300006507561 : Rat) / 784528780462508676748)
def q11EdgeS004G017082P06AtanDown : Rat := ((-13811357363 : Rat) / 274877906944)
def q11EdgeS004G017082P06AtanUp : Rat := ((-55245429451 : Rat) / 1099511627776)
def q11EdgeS004G017082P06AtanIndex : Nat := 3
theorem q11EdgeS004G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P06AtanArgument = q11EdgeS004G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P06AtanArgument = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (0 : Int) * 87836416487500000000 ≤ (130254882750002169187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130254882750002169187 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P06AtanMagnitude = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (130254882750002169187 : Int) * 87836416487500000000 = (130254882750002169187 : Int) * 87836416487500000000 := rfl
  have hBridge11 : q11EdgeS004G017082P06AtanArgument = q11EdgeS004G017082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P06AtanMagnitude = q11EdgeS004G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P06AtanMagnitude = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt5 : (1 : Int) * 87836416487500000000 < (130254882750002169187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42418466262502169186 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87836416487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87836416487500000000 * (130254882750002169187 : Int) = (87836416487500000000 : Int) * 1 * (130254882750002169187 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P06AtanMagnitude) = N3.frac (87836416487500000000) (130254882750002169187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P06AtanReduced = N3.frac (87836416487500000000) (130254882750002169187) := rfl
  have hInt14 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87836416487500000000 : Int) * 130254882750002169187 = (87836416487500000000 : Int) * 130254882750002169187 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P06AtanMagnitude) = q11EdgeS004G017082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P06AtanIndex_exact : atIdx q11EdgeS004G017082P06AtanReduced = q11EdgeS004G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P06AtanReduced = N3.frac (87836416487500000000) (130254882750002169187) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (130254882750002169187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130254882750002169186 rfl
  have hInt12 : (1 : Int) * 130254882750002169187 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572436449149997830813 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (130254882750002169187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130254882750002169186 rfl
  have hInt24 : (3 : Int) * 130254882750002169187 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311926683649993492439 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (130254882750002169187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130254882750002169186 rfl
  have hInt36 : (5 : Int) * 130254882750002169187 ≤ (87836416487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51416918149989154065 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G017082P06AtanIndex]
theorem q11EdgeS004G017082P06AtanRatio_exact : (q11EdgeS004G017082P06AtanReduced - (q11EdgeS004G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P06AtanReduced * ((q11EdgeS004G017082P06AtanIndex : Rat) / 4)) = q11EdgeS004G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P06AtanReduced = N3.frac (87836416487500000000) (130254882750002169187) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G017082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G017082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521019531000008676748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87836416487500000000 : Int) * 4 - (3 : Int) * 130254882750002169187) * (521019531000008676748 : Int) = (-39418982300006507561 : Int) * 130254882750002169187 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082P06AtanReduced - ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-39418982300006507561) (521019531000008676748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87836416487500000000 : Int) * (3 : Int) * (130254882750002169187 : Int) = (65877312365625000000 : Int) * 130254882750002169187 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082P06AtanReduced * ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (65877312365625000000) (130254882750002169187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 130254882750002169187 + (65877312365625000000 : Int) * 1) * (130254882750002169187 : Int) = (196132195115627169187 : Int) * 1 * 130254882750002169187 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P06AtanReduced * ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (196132195115627169187) (130254882750002169187) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (521019531000008676748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (130254882750002169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (784528780462508676748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196132195115627169187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-39418982300006507561 : Int) * 130254882750002169187 * (784528780462508676748 : Int) = (-39418982300006507561 : Int) * 521019531000008676748 * (196132195115627169187 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P06AtanReduced - ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P06AtanReduced * ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-39418982300006507561) (784528780462508676748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P06AtanRatio = N3.frac (-39418982300006507561) (784528780462508676748) := rfl
  have hInt35 : (784528780462508676748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (784528780462508676748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-39418982300006507561 : Int) * 784528780462508676748 = (-39418982300006507561 : Int) * 784528780462508676748 := rfl
  have hBridge38 : ((q11EdgeS004G017082P06AtanReduced - ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P06AtanReduced * ((q11EdgeS004G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P06AtanDown_exact : rdn q11EdgeS004G017082P06AtanRatio = q11EdgeS004G017082P06AtanDown := by
  have hBridge1 : q11EdgeS004G017082P06AtanRatio = N3.frac (-39418982300006507561) (784528780462508676748) := rfl
  have hInt2 : 0 < (784528780462508676748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-55245429452 : Int) * 784528780462508676748 ≤ (-39418982300006507561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151631528431545167760 rfl
  have hInt4 : (-39418982300006507561 : Int) * 1099511627776 < ((-55245429452 : Int)+1) * 784528780462508676748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632897252030963508987 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P06AtanRatio) = N3.frac (-55245429452) 1099511627776 := root129_rdn_cert (-55245429452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55245429452 : Int) * 274877906944 = (-13811357363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P06AtanRatio) = q11EdgeS004G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P06AtanUp_exact : rup q11EdgeS004G017082P06AtanRatio = q11EdgeS004G017082P06AtanUp := by
  have hBridge1 : q11EdgeS004G017082P06AtanRatio = N3.frac (-39418982300006507561) (784528780462508676748) := rfl
  have hInt2 : 0 < (784528780462508676748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-55245429451 : Int)-1) * 784528780462508676748 < (-39418982300006507561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151631528431545167759 rfl
  have hInt4 : (-39418982300006507561 : Int) * 1099511627776 ≤ (-55245429451 : Int) * 784528780462508676748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632897252030963508988 rfl
  have hBridge5 : (rup q11EdgeS004G017082P06AtanRatio) = N3.frac (-55245429451) 1099511627776 := root129_rup_cert (-55245429451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P06AtanUp = N3.frac (-55245429451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55245429451 : Int) * 1099511627776 = (-55245429451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P06AtanRatio) = q11EdgeS004G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P06AtanH0 : Rat := ((8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G017082P06AtanH1 : Rat := ((37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G017082P06AtanH2 : Rat := ((298393884750532375429900550052992883426490257080565618813119477582412253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G017082P06AtanH3 : Rat := ((564082582776085871392227747073918187571233704879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G017082P06AtanH4 : Rat := ((829419718655181108786575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P06AtanP1 : Rat := ((190753592208494313769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G017082P06AtanP2 : Rat := ((36386932940444542569493495370006222985361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G017082P06AtanP3 : Rat := ((6940938167839387185504400111291710407889200373304436227735609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G017082P06AtanP4 : Rat := ((1324008888812408124930467829685325725462422498886696035593744501282686803220300321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G017082P06AtanP5 : Rat := ((252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G017082P06AtanP6 : Rat := ((48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G017082P06AtanH6_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 6 0 = q11EdgeS004G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P06AtanH5_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 5 1 = q11EdgeS004G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-190753592208494313769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH6)) = q11EdgeS004G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 5 0 q11EdgeS004G017082P06AtanH6 q11EdgeS004G017082P06AtanH5 q11EdgeS004G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_746cfe50dea40186 : q11EdgeS004G017082P06AtanH4 = N3.frac (829419718655181108786575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanH4_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 4 2 = q11EdgeS004G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH4 = N3.frac (829419718655181108786575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_746cfe50dea40186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-190753592208494313769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-190753592208494313769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH5) = N3.frac (-190753592208494313769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-190753592208494313769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829419718655181108786575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH5)) = N3.frac (829419718655181108786575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829419718655181108786575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829419718655181108786575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH5)) = q11EdgeS004G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 4 1 q11EdgeS004G017082P06AtanH5 q11EdgeS004G017082P06AtanH4 q11EdgeS004G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5baa1f5281c1ad2 : q11EdgeS004G017082P06AtanH3 = N3.frac (564082582776085871392227747073918187571233704879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanH3_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 3 3 = q11EdgeS004G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH3 = N3.frac (564082582776085871392227747073918187571233704879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b5baa1f5281c1ad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH4 = N3.frac (829419718655181108786575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_746cfe50dea40186
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-190753592208494313769 : Int) * (829419718655181108786575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-158214790782034500979070975440269490904851175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH4) = N3.frac (-158214790782034500979070975440269490904851175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-158214790782034500979070975440269490904851175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564082582776085871392227747073918187571233704879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH4)) = N3.frac (564082582776085871392227747073918187571233704879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564082582776085871392227747073918187571233704879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564082582776085871392227747073918187571233704879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH4)) = q11EdgeS004G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 3 2 q11EdgeS004G017082P06AtanH4 q11EdgeS004G017082P06AtanH3 q11EdgeS004G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8723af139d2d0ce1 : q11EdgeS004G017082P06AtanH2 = N3.frac (298393884750532375429900550052992883426490257080565618813119477582412253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanH2_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 2 4 = q11EdgeS004G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH2 = N3.frac (298393884750532375429900550052992883426490257080565618813119477582412253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8723af139d2d0ce1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH3 = N3.frac (564082582776085871392227747073918187571233704879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b5baa1f5281c1ad2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-190753592208494313769 : Int) * (564082582776085871392227747073918187571233704879 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-107600778966783722673462646376156296559680055312849771471470572178951 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH3) = N3.frac (-107600778966783722673462646376156296559680055312849771471470572178951) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-107600778966783722673462646376156296559680055312849771471470572178951 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298393884750532375429900550052992883426490257080565618813119477582412253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH3)) = N3.frac (298393884750532375429900550052992883426490257080565618813119477582412253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298393884750532375429900550052992883426490257080565618813119477582412253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298393884750532375429900550052992883426490257080565618813119477582412253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH3)) = q11EdgeS004G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 2 3 q11EdgeS004G017082P06AtanH3 q11EdgeS004G017082P06AtanH2 q11EdgeS004G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f809ea73aa736840 : q11EdgeS004G017082P06AtanH1 = N3.frac (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanH1_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 1 5 = q11EdgeS004G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH1 = N3.frac (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f809ea73aa736840
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH2 = N3.frac (298393884750532375429900550052992883426490257080565618813119477582412253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8723af139d2d0ce1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-190753592208494313769 : Int) * (298393884750532375429900550052992883426490257080565618813119477582412253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-56919705409211502759474395498058774411254672305768024686482239114824795017315597832892211557 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH2) = N3.frac (-56919705409211502759474395498058774411254672305768024686482239114824795017315597832892211557) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-56919705409211502759474395498058774411254672305768024686482239114824795017315597832892211557 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH2)) = N3.frac (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH2)) = q11EdgeS004G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 1 4 q11EdgeS004G017082P06AtanH2 q11EdgeS004G017082P06AtanH1 q11EdgeS004G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a056d0db94b0d040 : q11EdgeS004G017082P06AtanH0 = N3.frac (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanH0_exact : hsum (-q11EdgeS004G017082P06AtanDown ^ 2) 0 6 = q11EdgeS004G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge8 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (-190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P06AtanH0 = N3.frac (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a056d0db94b0d040
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P06AtanH1 = N3.frac (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f809ea73aa736840
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-190753592208494313769 : Int) * (37587505137252091371481401926307249641819881242640733887069393264954141624609146732436291296923 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-7169951627086070528502420727495928116389360486368150738460063911741687321430714490544608326866334004879347906232787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH1) = N3.frac (-7169951627086070528502420727495928116389360486368150738460063911741687321430714490544608326866334004879347906232787) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-7169951627086070528502420727495928116389360486368150738460063911741687321430714490544608326866334004879347906232787 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH1)) = N3.frac (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P06AtanDown ^ 2)) * q11EdgeS004G017082P06AtanH1)) = q11EdgeS004G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P06AtanDown ^ 2) 0 5 q11EdgeS004G017082P06AtanH1 q11EdgeS004G017082P06AtanH0 q11EdgeS004G017082P06AtanH1_exact hBridge33
theorem q11EdgeS004G017082P06AtanP0_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f02c10addc5df8f4 : q11EdgeS004G017082P06AtanP1 = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP1_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP1 = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f02c10addc5df8f4
  have hBridge2 : q11EdgeS004G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP0 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190753592208494313769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (190753592208494313769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP0 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 0 q11EdgeS004G017082P06AtanP0 q11EdgeS004G017082P06AtanP1 q11EdgeS004G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_370407fb9beab16c : q11EdgeS004G017082P06AtanP2 = N3.frac (36386932940444542569493495370006222985361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP2_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP2 = N3.frac (36386932940444542569493495370006222985361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_370407fb9beab16c
  have hBridge2 : q11EdgeS004G017082P06AtanP1 = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f02c10addc5df8f4
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190753592208494313769 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (36386932940444542569493495370006222985361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP1 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (36386932940444542569493495370006222985361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36386932940444542569493495370006222985361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (36386932940444542569493495370006222985361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP1 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 1 q11EdgeS004G017082P06AtanP1 q11EdgeS004G017082P06AtanP2 q11EdgeS004G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3c50dcb55bd9c9ca : q11EdgeS004G017082P06AtanP3 = N3.frac (6940938167839387185504400111291710407889200373304436227735609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP3_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP3 = N3.frac (6940938167839387185504400111291710407889200373304436227735609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3c50dcb55bd9c9ca
  have hBridge2 : q11EdgeS004G017082P06AtanP2 = N3.frac (36386932940444542569493495370006222985361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_370407fb9beab16c
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36386932940444542569493495370006222985361 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6940938167839387185504400111291710407889200373304436227735609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP2 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (6940938167839387185504400111291710407889200373304436227735609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6940938167839387185504400111291710407889200373304436227735609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6940938167839387185504400111291710407889200373304436227735609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP2 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 2 q11EdgeS004G017082P06AtanP2 q11EdgeS004G017082P06AtanP3 q11EdgeS004G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1374d841d178c697 : q11EdgeS004G017082P06AtanP4 = N3.frac (1324008888812408124930467829685325725462422498886696035593744501282686803220300321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP4_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP4 = N3.frac (1324008888812408124930467829685325725462422498886696035593744501282686803220300321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1374d841d178c697
  have hBridge2 : q11EdgeS004G017082P06AtanP3 = N3.frac (6940938167839387185504400111291710407889200373304436227735609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3c50dcb55bd9c9ca
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6940938167839387185504400111291710407889200373304436227735609 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1324008888812408124930467829685325725462422498886696035593744501282686803220300321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP3 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (1324008888812408124930467829685325725462422498886696035593744501282686803220300321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1324008888812408124930467829685325725462422498886696035593744501282686803220300321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1324008888812408124930467829685325725462422498886696035593744501282686803220300321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP3 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 3 q11EdgeS004G017082P06AtanP3 q11EdgeS004G017082P06AtanP4 q11EdgeS004G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a484542607e079f : q11EdgeS004G017082P06AtanP5 = N3.frac (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP5_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP5 = N3.frac (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a484542607e079f
  have hBridge2 : q11EdgeS004G017082P06AtanP4 = N3.frac (1324008888812408124930467829685325725462422498886696035593744501282686803220300321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1374d841d178c697
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1324008888812408124930467829685325725462422498886696035593744501282686803220300321 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP4 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP4 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 4 q11EdgeS004G017082P06AtanP4 q11EdgeS004G017082P06AtanP5 q11EdgeS004G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c87a149046862a73 : q11EdgeS004G017082P06AtanP6 = N3.frac (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanP6_exact : (q11EdgeS004G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P06AtanP6 = N3.frac (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c87a149046862a73
  have hBridge2 : q11EdgeS004G017082P06AtanP5 = N3.frac (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5a484542607e079f
  have hBridge3 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13811357363 : Int) * (-13811357363 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (190753592208494313769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P06AtanDown ^ 2) = (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanDown) := pow_two q11EdgeS004G017082P06AtanDown
  have hBridge10 : (q11EdgeS004G017082P06AtanDown ^ 2) = N3.frac (190753592208494313769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252559451656943788697470742132658022812335707023783138903394472774731673389320378867471886756985419849 : Int) * (190753592208494313769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P06AtanP5 * (q11EdgeS004G017082P06AtanDown ^ 2)) = N3.frac (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P06AtanP5 * (q11EdgeS004G017082P06AtanDown ^ 2)) = q11EdgeS004G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P06AtanDown ^ 2) 5 q11EdgeS004G017082P06AtanP5 q11EdgeS004G017082P06AtanP6 q11EdgeS004G017082P06AtanP5_exact hBridge19
def q11EdgeS004G017082P06AtanSeries : QI := ⟨((-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947 : Rat) / (45045 * 2 ^ 494)), ((-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G017082P06AtanShifted : QI := ⟨((130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G017082P06AtanPositive : QI := ⟨((214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G017082P06AtanValue : QI := ⟨((1074770883399 : Rat) / 1099511627776), ((1074770883401 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4d0eb865f69a840f : q11EdgeS004G017082P06AtanSeries.lo = N3.frac (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6803439c9f37758 : q11EdgeS004G017082P06AtanSeries.hi = N3.frac (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanSeries_exact : atser q11EdgeS004G017082P06AtanRatio = q11EdgeS004G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P06AtanRatio q11EdgeS004G017082P06AtanDown q11EdgeS004G017082P06AtanUp q11EdgeS004G017082P06AtanH0 q11EdgeS004G017082P06AtanP6 q11EdgeS004G017082P06AtanSeries
    q11EdgeS004G017082P06AtanDown_exact q11EdgeS004G017082P06AtanUp_exact q11EdgeS004G017082P06AtanH0_exact q11EdgeS004G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06AtanDown = N3.frac (-13811357363) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G017082P06AtanUp = N3.frac (-55245429451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P06AtanH0 = N3.frac (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a056d0db94b0d040
  have hBridge7 : q11EdgeS004G017082P06AtanP6 = N3.frac (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c87a149046862a73
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13811357363 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13811357362 rfl
  have hBridge11 : q11EdgeS004G017082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13811357363 : Int) * (8525827015279593333880677200959855436546191675273805143289092226445222433818433958543857427496648209457306026244587053 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-117753243723146124895538608422903130050957823683902173706793073959300286177491008058463942039678070905508929819717448633346021239 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) = N3.frac (-117753243723146124895538608422903130050957823683902173706793073959300286177491008058463942039678070905508929819717448633346021239) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082P06AtanDown) = N3.frac (13811357363) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13811357363) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13811357363 : Int) * (48176622649769588995220970604996359085974668054856543878836535582662311321058910274186545123172840353122201586555606600881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) = N3.frac (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat)) = N3.frac (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-117753243723146124895538608422903130050957823683902173706793073959300286177491008058463942039678070905508929819717448633346021239 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) - (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat))) = N3.frac (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-117753243723146124895538608422903130050957823683902173706793073959300286177491008058463942039678070905508929819717448633346021239 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (665384551958367783222628924177323028650268181670923815209701565593014608606705237372142688822464950532717838921245059036009201636803 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-115663386052732061754387617969742396200763498945530465604430823338827313502882288074361530085999008468175423140684936215874564498151431958127630343861157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) + (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat))) = N3.frac (-115663386052732061754387617969742396200763498945530465604430823338827313502882288074361530085999008468175423140684936215874564498151431958127630343861157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55245429451 : Int) * 274877906944 - (-13811357363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G017082P06AtanUp - q11EdgeS004G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-115663386052732061754387617969742396200763498945530465604430823338827313502882288074361530085999008468175423140684936215874564498151431958127630343861157 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) + (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P06AtanUp - q11EdgeS004G017082P06AtanDown)) = N3.frac (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082P06AtanSeries.lo = N3.frac (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d0eb865f69a840f
  have hBridge53 : q11EdgeS004G017082P06AtanSeries.hi = N3.frac (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6803439c9f37758
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) - (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat))) = q11EdgeS004G017082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082P06AtanDown * q11EdgeS004G017082P06AtanH0) + (((-q11EdgeS004G017082P06AtanDown) * q11EdgeS004G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P06AtanUp - q11EdgeS004G017082P06AtanDown)) = q11EdgeS004G017082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_81acb624cb50e024 : q11EdgeS004G017082P06AtanShifted.lo = N3.frac (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd16dbe090f83d9a : q11EdgeS004G017082P06AtanShifted.hi = N3.frac (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanShifted_exact : atanS q11EdgeS004G017082P06AtanReduced = q11EdgeS004G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P06AtanReduced q11EdgeS004G017082P06AtanRatio q11EdgeS004G017082P06AtanIndex q11EdgeS004G017082P06AtanSeries q11EdgeS004G017082P06AtanShifted
    q11EdgeS004G017082P06AtanIndex_exact q11EdgeS004G017082P06AtanRatio_exact q11EdgeS004G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P06AtanSeries.lo = N3.frac (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d0eb865f69a840f
  have hBridge9 : q11EdgeS004G017082P06AtanSeries.hi = N3.frac (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6803439c9f37758
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-115663386052732066365502563041231133933581943494379054150789322318329352906114137633952767730466303457124256680367043407609188222379691077671397686905947 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G017082P06AtanSeries.lo) = N3.frac (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-115663386050636672932890298777115561581479328433533039998532567849203011037468406683445177480800398811893728432801125157586291859110403725784529724371877 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G017082P06AtanSeries.hi) = N3.frac (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P06AtanShifted.lo = N3.frac (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81acb624cb50e024
  have hBridge21 : q11EdgeS004G017082P06AtanShifted.hi = N3.frac (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd16dbe090f83d9a
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G017082P06AtanSeries.lo) = q11EdgeS004G017082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G017082P06AtanSeries.hi) = q11EdgeS004G017082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_26066cd4dc9b053c : q11EdgeS004G017082P06AtanPositive.lo = N3.frac (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cd28fbafef18340 : q11EdgeS004G017082P06AtanPositive.hi = N3.frac (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P06AtanPositive_exact : atanP q11EdgeS004G017082P06AtanMagnitude = q11EdgeS004G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P06AtanMagnitude q11EdgeS004G017082P06AtanReduced q11EdgeS004G017082P06AtanShifted q11EdgeS004G017082P06AtanPositive
    q11EdgeS004G017082P06AtanReduced_exact q11EdgeS004G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06AtanMagnitude = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (1 : Int) * 87836416487500000000 < (130254882750002169187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42418466262502169186 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P06AtanShifted.lo = N3.frac (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81acb624cb50e024
  have hBridge24 : q11EdgeS004G017082P06AtanShifted.hi = N3.frac (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd16dbe090f83d9a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (130357898057813326506780872676103198719940331164332423343357615589552934764736352437246639483267452245436575754632352081260100304425348521735109172651786946328849706859 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P06AtanShifted.hi) = N3.frac (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (130357898057613494216616290553485122006453851205756840675833946991932066479682977609580988455651090772502879977643727865001087101734627465989969840650443744438131986581 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P06AtanShifted.lo) = N3.frac (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P06AtanPositive.lo = N3.frac (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26066cd4dc9b053c
  have hBridge46 : q11EdgeS004G017082P06AtanPositive.hi = N3.frac (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cd28fbafef18340
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P06AtanShifted.hi) = q11EdgeS004G017082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P06AtanShifted.lo) = q11EdgeS004G017082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P06AtanValue_exact : atanI q11EdgeS004G017082P06AtanArgument = q11EdgeS004G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P06AtanArgument q11EdgeS004G017082P06AtanMagnitude q11EdgeS004G017082P06AtanPositive q11EdgeS004G017082P06AtanValue
    q11EdgeS004G017082P06AtanMagnitude_exact q11EdgeS004G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06AtanArgument = N3.frac (130254882750002169187) (87836416487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87836416487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87836416487499999999 rfl
  have hInt7 : (0 : Int) * 87836416487500000000 ≤ (130254882750002169187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130254882750002169187 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P06AtanPositive.lo = N3.frac (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26066cd4dc9b053c
  have hBridge10 : q11EdgeS004G017082P06AtanPositive.hi = N3.frac (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cd28fbafef18340
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1074770883399 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72635717959103651320309973170583377239321689625208860309968905054730026580870616484896605740976256841568619396326864113717311790456945033416648381675036313280741113856 rfl
  have hInt13 : (214773454165053937793401121581248534382402644182887379958450359086826882276790407017489562692646110402363226459242898353767815165276717890938837624877298691948158226581 : Int) * 1099511627776 < ((1074770883399 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147081724929933645652477600604468460639499565587828054518860353142652582755279918449977126153547174159828887029241512961791210185282962484742478146324963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P06AtanPositive.lo) = N3.frac (1074770883399) 1099511627776 := root129_rdn_cert (1074770883399 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1074770883401 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72636202919041415338681726104115402870705061133389083035604415261992795518537242676581453342274491238366738225073308864179049229627108346503940069444085240030480564223 rfl
  have hInt17 : (214773454165253770084664290918311797580753062010338221815368133960512935135987928136142126766943224549971290895704139725033815900095280832061519566757341431429671579499 : Int) * 1099511627776 ≤ (1074770883401 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147081239969995881634105847670936435008116194079647831793224842935389813817613292258292278552248939763030768200495068211329472746112799171655186458555914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G017082P06AtanPositive.hi) = N3.frac (1074770883401) 1099511627776 := root129_rup_cert (1074770883401 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P06AtanValue.lo = N3.frac (1074770883399) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082P06AtanValue.hi = N3.frac (1074770883401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1074770883399 : Int) * 1099511627776 = (1074770883399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P06AtanPositive.lo) = q11EdgeS004G017082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1074770883401 : Int) * 1099511627776 = (1074770883401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P06AtanPositive.hi) = q11EdgeS004G017082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P06 : EV := ⟨⟨((-34546568079 : Rat) / 549755813888), ((-34546568077 : Rat) / 549755813888)⟩, ⟨((312001206357 : Rat) / 1099511627776), ((624002412717 : Rat) / 2199023255552)⟩, ⟨((1074770883399 : Rat) / 1099511627776), ((1074770883401 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082P06AtU_exact : edge q11EdgeS004G017082P06U q11EdgeS004G017082Y = q11EdgeS004G017082P06 := by
  refine q11Edge082_exact q11EdgeS004G017082P06U q11EdgeS004G017082Y q11EdgeS004G017082P06LogArgument q11EdgeS004G017082P06AtanArgument q11EdgeS004G017082P06LogValue q11EdgeS004G017082P06AtanValue q11EdgeS004G017082P06
    q11EdgeS004G017082P06LogArgument_exact q11EdgeS004G017082P06AtanArgument_exact q11EdgeS004G017082P06LogValue_exact q11EdgeS004G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P06U = N3.frac (390764648250006507561) (354871197835153445000) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (390764648250006507561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390764648250006507561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P06LogValue.lo = N3.frac (312001206357) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G017082P06LogValue.hi = N3.frac (624002412717) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (312001206357 : Int) * (1099511627776 : Int) = (312001206357 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) = N3.frac (312001206357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (624002412717 : Int) * (2199023255552 : Int) = (624002412717 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) = N3.frac (624002412717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P06AtanValue.lo = N3.frac (1074770883399) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082P06AtanValue.hi = N3.frac (1074770883401) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((312001206357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-787510421419 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-787510421419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (390764648250006507561 : Int) * (-787510421419 : Int) * (390185008382548491626684088320000 : Int) = (-307731232819009925638855519849059 : Int) * 354871197835153445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (-307731232819009925638855519849059) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1074770883399 : Int) * (2438656302390928072666775552 : Int) = (1770075430178866193268984375 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.lo) = N3.frac (1770075430178866193268984375) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (390185008382548491626684088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-307731232819009925638855519849059 : Int) * 2438656302390928072666775552 + (1770075430178866193268984375 : Int) * 390185008382548491626684088320000) * (390185008382548491626684088320000 : Int) = (-24519163990391334715818019849059 : Int) * 390185008382548491626684088320000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.lo)) = N3.frac (-24519163990391334715818019849059) (390185008382548491626684088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((624002412717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1575020842835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1575020842835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (390764648250006507561 : Int) * (-1575020842835 : Int) * (156074003353019396650673635328000 : Int) = (-123092493127369511466592204035087 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (-123092493127369511466592204035087) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1074770883401 : Int) * (2438656302390928072666775552 : Int) = (1770075430182160058887265625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.hi) = N3.frac (1770075430182160058887265625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-123092493127369511466592204035087 : Int) * 2438656302390928072666775552 + (1770075430182160058887265625 : Int) * 156074003353019396650673635328000) * (156074003353019396650673635328000 : Int) = (-9807665595711267697807204035087 : Int) * 156074003353019396650673635328000 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.hi)) = N3.frac (-9807665595711267697807204035087) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (390185008382548491626684088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-69093136158 : Int) * 390185008382548491626684088320000 ≤ (-24519163990391334715818019849059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203934226365677240713918562697216 rfl
  have hInt80 : (-24519163990391334715818019849059 : Int) * 1099511627776 < ((-69093136158 : Int)+1) * 390185008382548491626684088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186250782016871250912765525622783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.lo))) = N3.frac (-69093136158) 1099511627776 := root129_rdn_cert (-69093136158 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (156074003353019396650673635328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-69093136154 : Int)-1) * 156074003353019396650673635328000 < (-9807665595711267697807204035087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102927032220457483748459296063487 rfl
  have hInt84 : (-9807665595711267697807204035087 : Int) * 1099511627776 ≤ (-69093136154 : Int) * 156074003353019396650673635328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53146971132561912902214339264512 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.hi))) = N3.frac (-69093136154) 1099511627776 := root129_rup_cert (-69093136154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P06.g.lo = N3.frac (-34546568079) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-69093136158 : Int) * 549755813888 = (-34546568079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.lo))) = q11EdgeS004G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P06.g.hi = N3.frac (-34546568077) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-69093136154 : Int) * 549755813888 = (-34546568077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P06AtanValue.hi))) = q11EdgeS004G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P06.l.lo = N3.frac (312001206357) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (312001206357 : Int) * 1099511627776 = (312001206357 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.lo) = q11EdgeS004G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P06.l.hi = N3.frac (624002412717) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (624002412717 : Int) * 2199023255552 = (624002412717 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P06LogValue.hi) = q11EdgeS004G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P06.a.lo = N3.frac (1074770883399) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1074770883399 : Int) * 1099511627776 = (1074770883399 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082P06AtanValue.lo = q11EdgeS004G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P06.a.hi = N3.frac (1074770883401) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1074770883401 : Int) * 1099511627776 = (1074770883401 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082P06AtanValue.hi = q11EdgeS004G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P06_exact : edge (q11EdgeS004G017082X - pinnedEdge 6) q11EdgeS004G017082Y = q11EdgeS004G017082P06 := by
  rw [q11EdgeS004G017082P06U_exact]
  exact q11EdgeS004G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
