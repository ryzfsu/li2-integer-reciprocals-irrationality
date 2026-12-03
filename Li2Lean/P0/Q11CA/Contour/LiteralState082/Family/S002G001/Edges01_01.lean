/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082P01U : Rat := ((5073356104274233123103 : Rat) / 2509794165509837922500)
def q11EdgeS002G001082P01LogArgument : Rat := ((25867346119151976017558005747230825152348609 : Rat) / 6299066753227223711232379132219116006250000)
def q11EdgeS002G001082P01AtanArgument : Rat := ((724765157753461874729 : Rat) / 51190711525000000000)
theorem q11EdgeS002G001082P01U_exact : q11EdgeS002G001082X - pinnedEdge 1 = q11EdgeS002G001082P01U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (12 : Int) * 5019588331019675845000) * (2509794165509837922500 : Int) = (5073356104274233123103 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 1) = N3.frac (5073356104274233123103) (2509794165509837922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P01U = N3.frac (5073356104274233123103) (2509794165509837922500) := rfl
  have hInt9 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5073356104274233123103 : Int) * 2509794165509837922500 = (5073356104274233123103 : Int) * 2509794165509837922500 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 1) = q11EdgeS002G001082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P01LogArgument_exact : q11EdgeS002G001082P01U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P01LogArgument := by
  have hBridge1 : q11EdgeS002G001082P01U = N3.frac (5073356104274233123103) (2509794165509837922500) := rfl
  have hInt2 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5073356104274233123103 : Int) * (5073356104274233123103 : Int) * (6299066753227223711232379132219116006250000 : Int) = (25738942160776623394102380747230825152348609 : Int) * 2509794165509837922500 * 2509794165509837922500 := rfl
  have hBridge6 : (q11EdgeS002G001082P01U * q11EdgeS002G001082P01U) = N3.frac (25738942160776623394102380747230825152348609) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01U ^ 2) = (q11EdgeS002G001082P01U * q11EdgeS002G001082P01U) := pow_two q11EdgeS002G001082P01U
  have hBridge8 : (q11EdgeS002G001082P01U ^ 2) = N3.frac (25738942160776623394102380747230825152348609) (6299066753227223711232379132219116006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25738942160776623394102380747230825152348609 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 6299066753227223711232379132219116006250000) * (6299066753227223711232379132219116006250000 : Int) = (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P01U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P01LogArgument = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := rfl
  have hInt23 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 = (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P01U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P01AtanArgument_exact : q11EdgeS002G001082P01U / q11EdgeS002G001082Y = q11EdgeS002G001082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P01U = N3.frac (5073356104274233123103) (2509794165509837922500) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5073356104274233123103 : Int) * 1003917666203935169 * (51190711525000000000 : Int) = (724765157753461874729 : Int) * 2509794165509837922500 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P01U / q11EdgeS002G001082Y) = N3.frac (724765157753461874729) (51190711525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P01AtanArgument = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hInt10 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (724765157753461874729 : Int) * 51190711525000000000 = (724765157753461874729 : Int) * 51190711525000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P01U / q11EdgeS002G001082Y) = q11EdgeS002G001082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P01LogK : Int := 2
def q11EdgeS002G001082P01LogDown : Rat := ((564398047995 : Rat) / 549755813888)
def q11EdgeS002G001082P01LogUp : Rat := ((1128796095991 : Rat) / 1099511627776)
def q11EdgeS002G001082P01LogY : Rat := ((14642234107 : Rat) / 1114153861883)
theorem q11EdgeS002G001082P01LogK_exact : logRed q11EdgeS002G001082P01LogArgument = q11EdgeS002G001082P01LogK := by
  have hBridge1 : q11EdgeS002G001082P01LogArgument = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := rfl
  have hInt2 : (6299066753227223711232379132219116006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2410567443703912195349353725459044914671711 : Int) * 25867346119151976017558005747230825152348609 + (9899082650283383376306082451419657478452138 : Int) * 6299066753227223711232379132219116006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P01LogArgument.num = (25867346119151976017558005747230825152348609 : Int) ∧ q11EdgeS002G001082P01LogArgument.den = (6299066753227223711232379132219116006250000 : Nat) := N3.canonical hInt2 (-2410567443703912195349353725459044914671711) (9899082650283383376306082451419657478452138) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25867346119151976017558005747230825152348609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25867346119151976017558005747230825152348609 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25867346119151976017558005747230825152348609 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6299066753227223711232379132219116006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6299066753227223711232379132219116006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6299066753227223711232379132219116006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25867346119151976017558005747230825152348609 : Int) * 1 * (25196267012908894844929516528876464025000000 : Int) = (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P01LogArgument / pow2z (2 : Int)) = N3.frac (25867346119151976017558005747230825152348609) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25867346119151976017558005747230825152348609 : Int) * 3 ≤ (4 : Int) * 25196267012908894844929516528876464025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23183029694179651327044048873813380642954173 rfl
  have hBridge42 : (q11EdgeS002G001082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt45 : (2 : Int) * 25196267012908894844929516528876464025000000 ≤ (25867346119151976017558005747230825152348609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27209504331638138362814984183939547407045827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25867346119151976017558005747230825152348609 : Int) - (Nat.log2 6299066753227223711232379132219116006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G001082P01LogDown_exact : rdn (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK) = q11EdgeS002G001082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogArgument = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := rfl
  have hInt10 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25867346119151976017558005747230825152348609 : Int) * 1 * (25196267012908894844929516528876464025000000 : Int) = (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK) = N3.frac (25867346119151976017558005747230825152348609) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25196267012908894844929516528876464025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128796095990 : Int) * 25196267012908894844929516528876464025000000 ≤ (25867346119151976017558005747230825152348609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20806165290242151124199075246780511249363584 rfl
  have hInt18 : (25867346119151976017558005747230825152348609 : Int) * 1099511627776 < ((1128796095990 : Int)+1) * 25196267012908894844929516528876464025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4390101722666743720730441282095952775636415 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK)) = N3.frac (1128796095990) 1099511627776 := root129_rdn_cert (1128796095990 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P01LogDown = N3.frac (564398047995) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128796095990 : Int) * 549755813888 = (564398047995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK)) = q11EdgeS002G001082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P01LogUp_exact : rup (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK) = q11EdgeS002G001082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G001082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogArgument = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := rfl
  have hInt10 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25867346119151976017558005747230825152348609 : Int) * 1 * (25196267012908894844929516528876464025000000 : Int) = (25867346119151976017558005747230825152348609 : Int) * 6299066753227223711232379132219116006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK) = N3.frac (25867346119151976017558005747230825152348609) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25196267012908894844929516528876464025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128796095991 : Int)-1) * 25196267012908894844929516528876464025000000 < (25867346119151976017558005747230825152348609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20806165290242151124199075246780511249363583 rfl
  have hInt18 : (25867346119151976017558005747230825152348609 : Int) * 1099511627776 ≤ (1128796095991 : Int) * 25196267012908894844929516528876464025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4390101722666743720730441282095952775636416 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK)) = N3.frac (1128796095991) 1099511627776 := root129_rup_cert (1128796095991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P01LogUp = N3.frac (1128796095991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128796095991 : Int) * 1099511627776 = (1128796095991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P01LogArgument / pow2z q11EdgeS002G001082P01LogK)) = q11EdgeS002G001082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P01LogY_exact : logCoordinate q11EdgeS002G001082P01LogDown = q11EdgeS002G001082P01LogY := by
  have hBridge1 : q11EdgeS002G001082P01LogDown = N3.frac (564398047995) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((564398047995 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (14642234107 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P01LogDown - (1 : Rat)) = N3.frac (14642234107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((564398047995 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1114153861883 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P01LogDown + (1 : Rat)) = N3.frac (1114153861883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14642234107 : Int) * 549755813888 * (1114153861883 : Int) = (14642234107 : Int) * 549755813888 * (1114153861883 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P01LogDown - (1 : Rat)) / (q11EdgeS002G001082P01LogDown + (1 : Rat))) = N3.frac (14642234107) (1114153861883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P01LogDown = ((q11EdgeS002G001082P01LogDown - (1 : Rat)) / (q11EdgeS002G001082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P01LogDown = N3.frac (14642234107) (1114153861883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt23 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14642234107 : Int) * 1114153861883 = (14642234107 : Int) * 1114153861883 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P01LogDown = q11EdgeS002G001082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P01LogH0 : Rat := ((10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852 : Rat) / 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785)
def q11EdgeS002G001082P01LogH1 : Rat := ((2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283 : Rat) / 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065)
def q11EdgeS002G001082P01LogH2 : Rat := ((1325738399379499987283734034457790804954137891339687854690046502360891941472 : Rat) / 6627874231142921798519418026294737893417897774779936858268939202695079269585)
def q11EdgeS002G001082P01LogH3 : Rat := ((152571781925771681020003173948913411810949729543039 : Rat) / 1067859005440902469027294874736178959222218074951653)
def q11EdgeS002G001082P01LogH4 : Rat := ((13656656662613631190149620 : Rat) / 122892543966931500990263211)
def q11EdgeS002G001082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P01LogP1 : Rat := ((214395019644194087449 : Rat) / 1241338827948803040305689)
def q11EdgeS002G001082P01LogP2 : Rat := ((45965224448234368651618055366249859327601 : Rat) / 1540922085773308036114422618666924905082565764721)
def q11EdgeS002G001082P01LogP3 : Rat := ((9854715198528997801335461013797936323241629222287546933379849 : Rat) / 1912806415914263145315849358238019594059999357800847578143993997891797769)
def q11EdgeS002G001082P01LogP4 : Rat := ((2112801858576562520054452995222792521489457226133345474624902329597521223840415201 : Rat) / 2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841)
def q11EdgeS002G001082P01LogP5 : Rat := ((452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249 : Rat) / 2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449)
def q11EdgeS002G001082P01LogP6 : Rat := ((97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801 : Rat) / 3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361)
theorem q11EdgeS002G001082P01LogH6_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 6 0 = q11EdgeS002G001082P01LogH6 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P01LogH5_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 5 1 = q11EdgeS002G001082P01LogH5 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1241338827948803040305689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH6)) = q11EdgeS002G001082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 5 0 q11EdgeS002G001082P01LogH6 q11EdgeS002G001082P01LogH5 q11EdgeS002G001082P01LogH6_exact hBridge32
theorem q11EdgeS002G001082P01LogH4_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 4 2 = q11EdgeS002G001082P01LogH4 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH4 = N3.frac (13656656662613631190149620) (122892543966931500990263211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13654727107436833443362579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (1 : Int) * (13654727107436833443362579 : Int) = (214395019644194087449 : Int) * 1241338827948803040305689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH5) = N3.frac (214395019644194087449) (13654727107436833443362579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13654727107436833443362579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122892543966931500990263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13654727107436833443362579 + (214395019644194087449 : Int) * 9) * (122892543966931500990263211 : Int) = (13656656662613631190149620 : Int) * 9 * 13654727107436833443362579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH5)) = N3.frac (13656656662613631190149620) (122892543966931500990263211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122892543966931500990263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122892543966931500990263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13656656662613631190149620 : Int) * 122892543966931500990263211 = (13656656662613631190149620 : Int) * 122892543966931500990263211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH5)) = q11EdgeS002G001082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 4 1 q11EdgeS002G001082P01LogH5 q11EdgeS002G001082P01LogH4 q11EdgeS002G001082P01LogH5_exact hBridge32
theorem q11EdgeS002G001082P01LogH3_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 3 3 = q11EdgeS002G001082P01LogH3 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH3 = N3.frac (152571781925771681020003173948913411810949729543039) (1067859005440902469027294874736178959222218074951653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH4 = N3.frac (13656656662613631190149620) (122892543966931500990263211) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122892543966931500990263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152551286491557495575327839248025565603174010707379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (13656656662613631190149620 : Int) * (152551286491557495575327839248025565603174010707379 : Int) = (2927919173455063525047814412549458253674119380 : Int) * 1241338827948803040305689 * 122892543966931500990263211 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH4) = N3.frac (2927919173455063525047814412549458253674119380) (152551286491557495575327839248025565603174010707379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152551286491557495575327839248025565603174010707379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1067859005440902469027294874736178959222218074951653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152551286491557495575327839248025565603174010707379 + (2927919173455063525047814412549458253674119380 : Int) * 7) * (1067859005440902469027294874736178959222218074951653 : Int) = (152571781925771681020003173948913411810949729543039 : Int) * 7 * 152551286491557495575327839248025565603174010707379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH4)) = N3.frac (152571781925771681020003173948913411810949729543039) (1067859005440902469027294874736178959222218074951653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1067859005440902469027294874736178959222218074951653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1067859005440902469027294874736178959222218074951653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152571781925771681020003173948913411810949729543039 : Int) * 1067859005440902469027294874736178959222218074951653 = (152571781925771681020003173948913411810949729543039 : Int) * 1067859005440902469027294874736178959222218074951653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH4)) = q11EdgeS002G001082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 3 2 q11EdgeS002G001082P01LogH4 q11EdgeS002G001082P01LogH3 q11EdgeS002G001082P01LogH4_exact hBridge32
theorem q11EdgeS002G001082P01LogH2_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 2 4 = q11EdgeS002G001082P01LogH2 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH2 = N3.frac (1325738399379499987283734034457790804954137891339687854690046502360891941472) (6627874231142921798519418026294737893417897774779936858268939202695079269585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH3 = N3.frac (152571781925771681020003173948913411810949729543039) (1067859005440902469027294874736178959222218074951653) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1067859005440902469027294874736178959222218074951653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1325574846228584359703883605258947578683579554955987371653787840539015853917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (152571781925771681020003173948913411810949729543039 : Int) * (1325574846228584359703883605258947578683579554955987371653787840539015853917 : Int) = (32710630183125515970085839768645254111667276740096607251732364375217511 : Int) * 1241338827948803040305689 * 1067859005440902469027294874736178959222218074951653 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH3) = N3.frac (32710630183125515970085839768645254111667276740096607251732364375217511) (1325574846228584359703883605258947578683579554955987371653787840539015853917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1325574846228584359703883605258947578683579554955987371653787840539015853917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6627874231142921798519418026294737893417897774779936858268939202695079269585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1325574846228584359703883605258947578683579554955987371653787840539015853917 + (32710630183125515970085839768645254111667276740096607251732364375217511 : Int) * 5) * (6627874231142921798519418026294737893417897774779936858268939202695079269585 : Int) = (1325738399379499987283734034457790804954137891339687854690046502360891941472 : Int) * 5 * 1325574846228584359703883605258947578683579554955987371653787840539015853917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH3)) = N3.frac (1325738399379499987283734034457790804954137891339687854690046502360891941472) (6627874231142921798519418026294737893417897774779936858268939202695079269585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6627874231142921798519418026294737893417897774779936858268939202695079269585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6627874231142921798519418026294737893417897774779936858268939202695079269585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1325738399379499987283734034457790804954137891339687854690046502360891941472 : Int) * 6627874231142921798519418026294737893417897774779936858268939202695079269585 = (1325738399379499987283734034457790804954137891339687854690046502360891941472 : Int) * 6627874231142921798519418026294737893417897774779936858268939202695079269585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH3)) = q11EdgeS002G001082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 2 3 q11EdgeS002G001082P01LogH3 q11EdgeS002G001082P01LogH2 q11EdgeS002G001082P01LogH3_exact hBridge32
theorem q11EdgeS002G001082P01LogH1_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 1 5 = q11EdgeS002G001082P01LogH1 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH1 = N3.frac (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283) (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH2 = N3.frac (1325738399379499987283734034457790804954137891339687854690046502360891941472) (6627874231142921798519418026294737893417897774779936858268939202695079269585) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6627874231142921798519418026294737893417897774779936858268939202695079269585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (1325738399379499987283734034457790804954137891339687854690046502360891941472 : Int) * (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) = (284231710178030326368570818854676864894927356448366320268425096613109993980585336270252957784928 : Int) * 1241338827948803040305689 * 6627874231142921798519418026294737893417897774779936858268939202695079269585 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH2) = N3.frac (284231710178030326368570818854676864894927356448366320268425096613109993980585336270252957784928) (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 + (284231710178030326368570818854676864894927356448366320268425096613109993980585336270252957784928 : Int) * 3) * (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) = (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283 : Int) * 3 * 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH2)) = N3.frac (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283) (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283 : Int) * 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 = (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283 : Int) * 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH2)) = q11EdgeS002G001082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 1 4 q11EdgeS002G001082P01LogH2 q11EdgeS002G001082P01LogH1 q11EdgeS002G001082P01LogH2_exact hBridge32
theorem q11EdgeS002G001082P01LogH0_exact : hsum (q11EdgeS002G001082P01LogY ^ 2) 0 6 = q11EdgeS002G001082P01LogH0 := by
  have hBridge1 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt2 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge6 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge8 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P01LogH0 = N3.frac (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852) (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P01LogH1 = N3.frac (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283) (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065) := rfl
  have hInt19 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (214395019644194087449 : Int) * (2742763441669854242326021848233756355843119550979563877586632896901995680173414530919898128037841283 : Int) * (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) = (588034821956185784405708352714544266021737425241297184295590620247253328449041538027700482455077583695149903242084357067 : Int) * 1241338827948803040305689 * 8227437629879028635998959832244705036934673870869346533799093415416147710538301836750883625240169065 := rfl
  have hBridge23 : ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH1) = N3.frac (588034821956185784405708352714544266021737425241297184295590620247253328449041538027700482455077583695149903242084357067) (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 + (588034821956185784405708352714544266021737425241297184295590620247253328449041538027700482455077583695149903242084357067 : Int) * 1) * (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) = (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852 : Int) * 1 * 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH1)) = N3.frac (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852) (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852 : Int) * 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 = (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852 : Int) * 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P01LogY ^ 2) * q11EdgeS002G001082P01LogH1)) = q11EdgeS002G001082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 0 5 q11EdgeS002G001082P01LogH1 q11EdgeS002G001082P01LogH0 q11EdgeS002G001082P01LogH1_exact hBridge32
theorem q11EdgeS002G001082P01LogP0_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P01LogP0 := by
  have hBridge1 : q11EdgeS002G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P01LogP1_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P01LogP1 := by
  have hBridge1 : q11EdgeS002G001082P01LogP1 = N3.frac (214395019644194087449) (1241338827948803040305689) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (214395019644194087449 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP0 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214395019644194087449 : Int) * 1241338827948803040305689 = (214395019644194087449 : Int) * 1241338827948803040305689 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP0 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 0 q11EdgeS002G001082P01LogP0 q11EdgeS002G001082P01LogP1 q11EdgeS002G001082P01LogP0_exact hBridge19
theorem q11EdgeS002G001082P01LogP2_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P01LogP2 := by
  have hBridge1 : q11EdgeS002G001082P01LogP2 = N3.frac (45965224448234368651618055366249859327601) (1540922085773308036114422618666924905082565764721) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP1 = N3.frac (214395019644194087449) (1241338827948803040305689) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1540922085773308036114422618666924905082565764721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214395019644194087449 : Int) * (214395019644194087449 : Int) * (1540922085773308036114422618666924905082565764721 : Int) = (45965224448234368651618055366249859327601 : Int) * 1241338827948803040305689 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP1 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (45965224448234368651618055366249859327601) (1540922085773308036114422618666924905082565764721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1540922085773308036114422618666924905082565764721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1540922085773308036114422618666924905082565764721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45965224448234368651618055366249859327601 : Int) * 1540922085773308036114422618666924905082565764721 = (45965224448234368651618055366249859327601 : Int) * 1540922085773308036114422618666924905082565764721 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP1 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 1 q11EdgeS002G001082P01LogP1 q11EdgeS002G001082P01LogP2 q11EdgeS002G001082P01LogP1_exact hBridge19
theorem q11EdgeS002G001082P01LogP3_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P01LogP3 := by
  have hBridge1 : q11EdgeS002G001082P01LogP3 = N3.frac (9854715198528997801335461013797936323241629222287546933379849) (1912806415914263145315849358238019594059999357800847578143993997891797769) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP2 = N3.frac (45965224448234368651618055366249859327601) (1540922085773308036114422618666924905082565764721) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (1540922085773308036114422618666924905082565764721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1912806415914263145315849358238019594059999357800847578143993997891797769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45965224448234368651618055366249859327601 : Int) * (214395019644194087449 : Int) * (1912806415914263145315849358238019594059999357800847578143993997891797769 : Int) = (9854715198528997801335461013797936323241629222287546933379849 : Int) * 1540922085773308036114422618666924905082565764721 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP2 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (9854715198528997801335461013797936323241629222287546933379849) (1912806415914263145315849358238019594059999357800847578143993997891797769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1912806415914263145315849358238019594059999357800847578143993997891797769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1912806415914263145315849358238019594059999357800847578143993997891797769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9854715198528997801335461013797936323241629222287546933379849 : Int) * 1912806415914263145315849358238019594059999357800847578143993997891797769 = (9854715198528997801335461013797936323241629222287546933379849 : Int) * 1912806415914263145315849358238019594059999357800847578143993997891797769 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP2 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 2 q11EdgeS002G001082P01LogP2 q11EdgeS002G001082P01LogP3 q11EdgeS002G001082P01LogP2_exact hBridge19
theorem q11EdgeS002G001082P01LogP4_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P01LogP4 := by
  have hBridge1 : q11EdgeS002G001082P01LogP4 = N3.frac (2112801858576562520054452995222792521489457226133345474624902329597521223840415201) (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP3 = N3.frac (9854715198528997801335461013797936323241629222287546933379849) (1912806415914263145315849358238019594059999357800847578143993997891797769) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (1912806415914263145315849358238019594059999357800847578143993997891797769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9854715198528997801335461013797936323241629222287546933379849 : Int) * (214395019644194087449 : Int) * (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 : Int) = (2112801858576562520054452995222792521489457226133345474624902329597521223840415201 : Int) * 1912806415914263145315849358238019594059999357800847578143993997891797769 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP3 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (2112801858576562520054452995222792521489457226133345474624902329597521223840415201) (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2112801858576562520054452995222792521489457226133345474624902329597521223840415201 : Int) * 2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 = (2112801858576562520054452995222792521489457226133345474624902329597521223840415201 : Int) * 2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP3 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 3 q11EdgeS002G001082P01LogP3 q11EdgeS002G001082P01LogP4 q11EdgeS002G001082P01LogP3_exact hBridge19
theorem q11EdgeS002G001082P01LogP5_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P01LogP5 := by
  have hBridge1 : q11EdgeS002G001082P01LogP5 = N3.frac (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249) (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP4 = N3.frac (2112801858576562520054452995222792521489457226133345474624902329597521223840415201) (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2112801858576562520054452995222792521489457226133345474624902329597521223840415201 : Int) * (214395019644194087449 : Int) * (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 : Int) = (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249 : Int) * 2374440874423962088311388118973940847600194479327372737027155386844487073748427658513963528207841 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP4 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249) (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249 : Int) * 2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 = (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249 : Int) * 2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP4 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 4 q11EdgeS002G001082P01LogP4 q11EdgeS002G001082P01LogP5 q11EdgeS002G001082P01LogP4_exact hBridge19
theorem q11EdgeS002G001082P01LogP6_exact : (q11EdgeS002G001082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P01LogP6 := by
  have hBridge1 : q11EdgeS002G001082P01LogP6 = N3.frac (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801) (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361) := rfl
  have hBridge2 : q11EdgeS002G001082P01LogP5 = N3.frac (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249) (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449) := rfl
  have hBridge3 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hInt4 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge8 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge10 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge9.trans hBridge8
  have hInt11 : (2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (452974195973811899688042177651171620924201675122908519629059275642647566923998478230569752613462912249 : Int) * (214395019644194087449 : Int) * (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 : Int) = (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801 : Int) * 2947485652091172120076482873045228236043587859624382852712152793347857653743055128576396815931516339658707289610966707449 * 1241338827948803040305689 := rfl
  have hBridge15 : (q11EdgeS002G001082P01LogP5 * (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801) (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801 : Int) * 3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 = (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801 : Int) * 3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 := rfl
  have hBridge19 : (q11EdgeS002G001082P01LogP5 * (q11EdgeS002G001082P01LogY ^ 2)) = q11EdgeS002G001082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01LogY ^ 2) 5 q11EdgeS002G001082P01LogP5 q11EdgeS002G001082P01LogP6 q11EdgeS002G001082P01LogP5_exact hBridge19
def q11EdgeS002G001082P01LogPositive : QI := ⟨((1553148044621 : Rat) / 1099511627776), ((1553148044623 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P01LogPositive_exact : logPos q11EdgeS002G001082P01LogArgument q11EdgeS002G001082P01LogK = q11EdgeS002G001082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P01LogArgument q11EdgeS002G001082P01LogK q11EdgeS002G001082P01LogDown q11EdgeS002G001082P01LogUp q11EdgeS002G001082P01LogY q11EdgeS002G001082P01LogH0 q11EdgeS002G001082P01LogP6 q11EdgeS002G001082P01LogPositive
    q11EdgeS002G001082P01LogDown_exact q11EdgeS002G001082P01LogUp_exact q11EdgeS002G001082P01LogY_exact q11EdgeS002G001082P01LogH0_exact q11EdgeS002G001082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01LogDown = N3.frac (564398047995) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P01LogUp = N3.frac (1128796095991) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P01LogY = N3.frac (14642234107) (1114153861883) := rfl
  have hBridge7 : q11EdgeS002G001082P01LogH0 = N3.frac (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852) (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785) := rfl
  have hBridge8 : q11EdgeS002G001082P01LogP6 = N3.frac (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801) (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (564398047995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564398047994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1114153861883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114153861882 rfl
  have hInt15 : (0 : Int) * 1114153861883 ≤ (14642234107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14642234107 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G001082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14642234107 : Int) * (10213625819317867581849418863454430382157053671023727881831905019570574023548135062055242667685159194501115908405241725667852 : Int) * (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) = (149550300327751900181465175020601636381877055492493185997645985318340761461164724361867835706941304695448886203611518373153359907828164 : Int) * 1114153861883 * 10213037784495911396065013155101715837891031933598486584647609428950326770219686020517214967202704116917420758501999641310785 := rfl
  have hBridge21 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0) = N3.frac (149550300327751900181465175020601636381877055492493185997645985318340761461164724361867835706941304695448886203611518373153359907828164) (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (149550300327751900181465175020601636381877055492493185997645985318340761461164724361867835706941304695448886203611518373153359907828164 : Int) * (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) = (299100600655503800362930350041203272763754110984986371995291970636681522922329448723735671413882609390897772407223036746306719815656328 : Int) * 1 * 11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) = N3.frac (299100600655503800362930350041203272763754110984986371995291970636681522922329448723735671413882609390897772407223036746306719815656328) (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4076497774850578163784801048665419366685411500891635723546188094459915198145416317805218274447255544488304036960936091244275758318279966757430531106693030763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14642234107 : Int) * (97115411644118424549338143371839773449724260284760051505773255070681006375918727697139444114395254727591111319050519262801 : Int) * (4076497774850578163784801048665419366685411500891635723546188094459915198145416317805218274447255544488304036960936091244275758318279966757430531106693030763 : Int) = (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 1114153861883 * 3658828384762769044552344806105463833144933055367888578951253555137083807996040607307749946570900355804806588365170036167770024343288646793377361 := rfl
  have hBridge31 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) = N3.frac (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707) (4076497774850578163784801048665419366685411500891635723546188094459915198145416317805218274447255544488304036960936091244275758318279966757430531106693030763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1114153861883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14642234107 : Int) * (14642234107 : Int) * (1241338827948803040305689 : Int) = (214395019644194087449 : Int) * 1114153861883 * 1114153861883 := rfl
  have hBridge36 : (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) = N3.frac (214395019644194087449) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G001082P01LogY ^ 2) = (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogY) := pow_two q11EdgeS002G001082P01LogY
  have hBridge38 : (q11EdgeS002G001082P01LogY ^ 2) = N3.frac (214395019644194087449) (1241338827948803040305689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1241338827948803040305689 - (214395019644194087449 : Int) * 1) * (1241338827948803040305689 : Int) = (1241124432929158846218240 : Int) * 1 * 1241338827948803040305689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2)) = N3.frac (1241124432929158846218240) (1241338827948803040305689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4076497774850578163784801048665419366685411500891635723546188094459915198145416317805218274447255544488304036960936091244275758318279966757430531106693030763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1241338827948803040305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4075793711785087192869944940515750321894985146734919724378767157689235050912577814738608911694927377854718384653230511600551634825453760302554428968355758080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1241124432929158846218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 1241338827948803040305689 * (4075793711785087192869944940515750321894985146734919724378767157689235050912577814738608911694927377854718384653230511600551634825453760302554428968355758080 : Int) = (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 4076497774850578163784801048665419366685411500891635723546188094459915198145416317805218274447255544488304036960936091244275758318279966757430531106693030763 * (1241124432929158846218240 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))) = N3.frac (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707) (4075793711785087192869944940515750321894985146734919724378767157689235050912577814738608911694927377854718384653230511600551634825453760302554428968355758080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4075793711785087192869944940515750321894985146734919724378767157689235050912577814738608911694927377854718384653230511600551634825453760302554428968355758080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * (2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 : Int) = (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 1 * 4075793711785087192869944940515750321894985146734919724378767157689235050912577814738608911694927377854718384653230511600551634825453760302554428968355758080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2)))) = N3.frac (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707) (2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G001082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G001082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G001082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G001082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1128796095991 : Int) * 549755813888 - (564398047995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128796095990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (564398047995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1128796095990 : Int) = (1 : Int) * 1099511627776 * (564398047995 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) / q11EdgeS002G001082P01LogDown) = N3.frac (1) (1128796095990) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((299100600655503800362930350041203272763754110984986371995291970636681522922329448723735671413882609390897772407223036746306719815656328 : Int) * 2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 - (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155) * (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) = (12374035445911098363584131332141804516301018133792532950510266294364827142066677879951795994095442197736377699712262017115133901471221781441508016057578261107 : Int) * 11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 * 2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) = N3.frac (12374035445911098363584131332141804516301018133792532950510266294364827142066677879951795994095442197736377699712262017115133901471221781441508016057578261107) (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G001082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12374035445911098363584131332141804516301018133792532950510266294364827142066677879951795994095442197736377699712262017115133901471221781441508016057578261107 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) * (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Int) = (63417233651673318539201381265364826395113582818409660023683766372313634669734724493023110182831324646857038001779819974488568232580659634292888304344725229698218082735333891 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogK : Rat) * L2.lo)) = N3.frac (63417233651673318539201381265364826395113582818409660023683766372313634669734724493023110182831324646857038001779819974488568232580659634292888304344725229698218082735333891) (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((299100600655503800362930350041203272763754110984986371995291970636681522922329448723735671413882609390897772407223036746306719815656328 : Int) * 2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 + (1421986592690855741883425067155208314144705613686859158468909862804336127274561658147100734946818608451287564105835272005845298553707 : Int) * 11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155) * (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) = (12374035445911098363584788289947627691653768276173558656751401148358350470997890516308411597386243045222441660251807447312238396325838677337174716585510073741 : Int) * 11378895489153117984349624376497775164465958410950830649409301023928850874015061536070963028792581977544127491484634006344291891968308155 * 2037896855892543596434972470257875160947492573367459862189383578844617525456288907369304455847463688927359192326615255800275817412726880151277214484177879040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) = N3.frac (12374035445911098363584788289947627691653768276173558656751401148358350470997890516308411597386243045222441660251807447312238396325838677337174716585510073741) (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128796095990 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12374035445911098363584788289947627691653768276173558656751401148358350470997890516308411597386243045222441660251807447312238396325838677337174716585510073741 : Int) * 1128796095990 + (1 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) * (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) = (12374035446328139293637179240170228878017009537811039724956883353399394862387703661351660284395116095196963225785256270546636446832745900311313157922470917517 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 * 1128796095990 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) / q11EdgeS002G001082P01LogDown)) = N3.frac (12374035446328139293637179240170228878017009537811039724956883353399394862387703661351660284395116095196963225785256270546636446832745900311313157922470917517) (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G001082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12374035446328139293637179240170228878017009537811039724956883353399394862387703661351660284395116095196963225785256270546636446832745900311313157922470917517 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240) * (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Int) = (63417233651713090661679347216850534584435954175877086809992470617683577733151445931891258756426417360467229746076325185147208378093852799790623572890788888893153888350920189 : Int) * 470754173711177570776478640629569162178870784447883228165747606713106648380402737602309329300764112142219973427448124089863713822339909314945036545845090058240 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) / q11EdgeS002G001082P01LogDown)) + ((q11EdgeS002G001082P01LogK : Rat) * L2.hi)) = N3.frac (63417233651713090661679347216850534584435954175877086809992470617683577733151445931891258756426417360467229746076325185147208378093852799790623572890788888893153888350920189) (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553148044621 : Int) * 44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 ≤ (63417233651673318539201381265364826395113582818409660023683766372313634669734724493023110182831324646857038001779819974488568232580659634292888304344725229698218082735333891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21143253717867667543586319812307279361402265257276606946782360115404432362470155510937791105909430816119006657723279859032336674261111429373691077107357394964809084269756416 rfl
  have hInt114 : (63417233651673318539201381265364826395113582818409660023683766372313634669734724493023110182831324646857038001779819974488568232580659634292888304344725229698218082735333891 : Int) * 1099511627776 < ((1553148044621 : Int)+1) * 44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23751362763071965899910254649588583425736748457311866198297024374904963273173110938257053073316882979182428186050383098146133348163577798202091369357666605035190915730243583 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogK : Rat) * L2.lo))) = N3.frac (1553148044621) 1099511627776 := root129_rdn_cert (1553148044621 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553148044623 : Int)-1) * 44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 < (63417233651713090661679347216850534584435954175877086809992470617683577733151445931891258756426417360467229746076325185147208378093852799790623572890788888893153888350920189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19978548362782816111645402192385530235632450255076049065770784586854422193901802254695868793862031335744779973296828373686386931769488562404855389385110723184021314851569663 rfl
  have hInt118 : (63417233651713090661679347216850534584435954175877086809992470617683577733151445931891258756426417360467229746076325185147208378093852799790623572890788888893153888350920189 : Int) * 1099511627776 ≤ (1553148044623 : Int) * 44894616480939633443496574461895862787139013714588473145079384490309395635643266449194844179226313795301434843773662957178470022424689227575782446465024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24916068118156817331851172269510332551506563459512424079308599903454973441741464194498975385364282459556654870476834583492083090655200665170927057079913276815978685148430336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) / q11EdgeS002G001082P01LogDown)) + ((q11EdgeS002G001082P01LogK : Rat) * L2.hi))) = N3.frac (1553148044623) 1099511627776 := root129_rup_cert (1553148044623 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G001082P01LogPositive.lo = N3.frac (1553148044621) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G001082P01LogPositive.hi = N3.frac (1553148044623) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553148044621 : Int) * 1099511627776 = (1553148044621 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogK : Rat) * L2.lo))) = q11EdgeS002G001082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553148044623 : Int) * 1099511627776 = (1553148044623 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P01LogY * q11EdgeS002G001082P01LogP6) / ((1 : Rat) - (q11EdgeS002G001082P01LogY ^ 2))))) + ((q11EdgeS002G001082P01LogUp - q11EdgeS002G001082P01LogDown) / q11EdgeS002G001082P01LogDown)) + ((q11EdgeS002G001082P01LogK : Rat) * L2.hi))) = q11EdgeS002G001082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G001082P01LogValue : QI := ⟨((1553148044621 : Rat) / 1099511627776), ((1553148044623 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P01LogValue_exact : logI q11EdgeS002G001082P01LogArgument = q11EdgeS002G001082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P01LogArgument q11EdgeS002G001082P01LogK q11EdgeS002G001082P01LogPositive q11EdgeS002G001082P01LogValue q11EdgeS002G001082P01LogK_exact q11EdgeS002G001082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01LogArgument = N3.frac (25867346119151976017558005747230825152348609) (6299066753227223711232379132219116006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6299066753227223711232379132219116006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6299066753227223711232379132219116006249999 rfl
  have hInt7 : (0 : Int) * 6299066753227223711232379132219116006250000 < (25867346119151976017558005747230825152348609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867346119151976017558005747230825152348608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P01LogPositive.lo = N3.frac (1553148044621) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082P01LogPositive.hi = N3.frac (1553148044623) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082P01LogValue.lo = N3.frac (1553148044621) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082P01LogValue.hi = N3.frac (1553148044623) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553148044621 : Int) * 1099511627776 = (1553148044621 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082P01LogPositive.lo = q11EdgeS002G001082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553148044623 : Int) * 1099511627776 = (1553148044623 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082P01LogPositive.hi = q11EdgeS002G001082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P01AtanMagnitude : Rat := ((724765157753461874729 : Rat) / 51190711525000000000)
def q11EdgeS002G001082P01AtanReduced : Rat := ((51190711525000000000 : Rat) / 724765157753461874729)
def q11EdgeS002G001082P01AtanRatio : Rat := ((51190711525000000000 : Rat) / 724765157753461874729)
def q11EdgeS002G001082P01AtanDown : Rat := ((38829669137 : Rat) / 549755813888)
def q11EdgeS002G001082P01AtanUp : Rat := ((77659338275 : Rat) / 1099511627776)
def q11EdgeS002G001082P01AtanIndex : Nat := 0
theorem q11EdgeS002G001082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P01AtanArgument = q11EdgeS002G001082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P01AtanArgument = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51190711525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51190711524999999999 rfl
  have hInt5 : (0 : Int) * 51190711525000000000 ≤ (724765157753461874729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724765157753461874729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P01AtanMagnitude = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hInt8 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724765157753461874729 : Int) * 51190711525000000000 = (724765157753461874729 : Int) * 51190711525000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P01AtanArgument = q11EdgeS002G001082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P01AtanMagnitude = q11EdgeS002G001082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P01AtanMagnitude = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51190711525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51190711524999999999 rfl
  have hInt5 : (1 : Int) * 51190711525000000000 < (724765157753461874729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673574446228461874728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51190711525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51190711525000000000 * (724765157753461874729 : Int) = (51190711525000000000 : Int) * 1 * (724765157753461874729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P01AtanMagnitude) = N3.frac (51190711525000000000) (724765157753461874729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P01AtanReduced = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hInt14 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51190711525000000000 : Int) * 724765157753461874729 = (51190711525000000000 : Int) * 724765157753461874729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P01AtanMagnitude) = q11EdgeS002G001082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P01AtanIndex_exact : atIdx q11EdgeS002G001082P01AtanReduced = q11EdgeS002G001082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P01AtanReduced = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (724765157753461874729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724765157753461874728 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51190711525000000000 : Int) * 8 < (1 : Int) * 724765157753461874729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315239465553461874728 rfl
  have hBridge13 : q11EdgeS002G001082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P01AtanIndex]
theorem q11EdgeS002G001082P01AtanRatio_exact : (q11EdgeS002G001082P01AtanReduced - (q11EdgeS002G001082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P01AtanReduced * ((q11EdgeS002G001082P01AtanIndex : Rat) / 4)) = q11EdgeS002G001082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P01AtanReduced = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51190711525000000000 : Int) * 1 - (0 : Int) * 724765157753461874729) * (724765157753461874729 : Int) = (51190711525000000000 : Int) * 724765157753461874729 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P01AtanReduced - ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (51190711525000000000) (724765157753461874729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51190711525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 724765157753461874729 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P01AtanReduced * ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P01AtanReduced * ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51190711525000000000 : Int) * 1 * (724765157753461874729 : Int) = (51190711525000000000 : Int) * 724765157753461874729 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P01AtanReduced - ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P01AtanReduced * ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51190711525000000000) (724765157753461874729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P01AtanRatio = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hInt35 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (724765157753461874729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51190711525000000000 : Int) * 724765157753461874729 = (51190711525000000000 : Int) * 724765157753461874729 := rfl
  have hBridge38 : ((q11EdgeS002G001082P01AtanReduced - ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P01AtanReduced * ((q11EdgeS002G001082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P01AtanDown_exact : rdn q11EdgeS002G001082P01AtanRatio = q11EdgeS002G001082P01AtanDown := by
  have hBridge1 : q11EdgeS002G001082P01AtanRatio = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hInt2 : 0 < (724765157753461874729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77659338274 : Int) * 724765157753461874729 ≤ (51190711525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679323694258376922254 rfl
  have hInt4 : (51190711525000000000 : Int) * 1099511627776 < ((77659338274 : Int)+1) * 724765157753461874729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45441463495084952474 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P01AtanRatio) = N3.frac (77659338274) 1099511627776 := root129_rdn_cert (77659338274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77659338274 : Int) * 549755813888 = (38829669137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P01AtanRatio) = q11EdgeS002G001082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P01AtanUp_exact : rup q11EdgeS002G001082P01AtanRatio = q11EdgeS002G001082P01AtanUp := by
  have hBridge1 : q11EdgeS002G001082P01AtanRatio = N3.frac (51190711525000000000) (724765157753461874729) := rfl
  have hInt2 : 0 < (724765157753461874729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77659338275 : Int)-1) * 724765157753461874729 < (51190711525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679323694258376922253 rfl
  have hInt4 : (51190711525000000000 : Int) * 1099511627776 ≤ (77659338275 : Int) * 724765157753461874729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45441463495084952475 rfl
  have hBridge5 : (rup q11EdgeS002G001082P01AtanRatio) = N3.frac (77659338275) 1099511627776 := root129_rup_cert (77659338275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P01AtanUp = N3.frac (77659338275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77659338275 : Int) * 1099511627776 = (77659338275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P01AtanRatio) = q11EdgeS002G001082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P01AtanH0 : Rat := ((1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G001082P01AtanH1 : Rat := ((1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G001082P01AtanH2 : Rat := ((2723390198656356622891562610542801011639120483509708556595173789984469491 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G001082P01AtanH3 : Rat := ((9008096666691288278132218590319480242556452609535 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G001082P01AtanH4 : Rat := ((3310976315092630217519063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G001082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P01AtanP1 : Rat := ((1507743205288890324769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G001082P01AtanP2 : Rat := ((2273289573094816873404863509035138294903361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G001082P01AtanP3 : Rat := ((3427536907487792324660871180688698048325106747259465856759648609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G001082P01AtanP4 : Rat := ((5167845483141614748320464684637816265834571789348528562171243800476213565628329096321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G001082P01AtanP5 : Rat := ((7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G001082P01AtanP6 : Rat := ((11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G001082P01AtanH6_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 6 0 = q11EdgeS002G001082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P01AtanH5_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 5 1 = q11EdgeS002G001082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1507743205288890324769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH6)) = q11EdgeS002G001082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 5 0 q11EdgeS002G001082P01AtanH6 q11EdgeS002G001082P01AtanH5 q11EdgeS002G001082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33f2783da95e54a9 : q11EdgeS002G001082P01AtanH4 = N3.frac (3310976315092630217519063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanH4_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 4 2 = q11EdgeS002G001082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH4 = N3.frac (3310976315092630217519063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33f2783da95e54a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1507743205288890324769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1507743205288890324769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH5) = N3.frac (-1507743205288890324769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1507743205288890324769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310976315092630217519063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH5)) = N3.frac (3310976315092630217519063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310976315092630217519063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310976315092630217519063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH5)) = q11EdgeS002G001082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 4 1 q11EdgeS002G001082P01AtanH5 q11EdgeS002G001082P01AtanH4 q11EdgeS002G001082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2836fd11785622d3 : q11EdgeS002G001082P01AtanH3 = N3.frac (9008096666691288278132218590319480242556452609535) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanH3_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 3 3 = q11EdgeS002G001082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH3 = N3.frac (9008096666691288278132218590319480242556452609535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2836fd11785622d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH4 = N3.frac (3310976315092630217519063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33f2783da95e54a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1507743205288890324769 : Int) * (3310976315092630217519063 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4992102041953361179011616016074420223518571447 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH4) = N3.frac (-4992102041953361179011616016074420223518571447) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4992102041953361179011616016074420223518571447 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008096666691288278132218590319480242556452609535 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH4)) = N3.frac (9008096666691288278132218590319480242556452609535) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008096666691288278132218590319480242556452609535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008096666691288278132218590319480242556452609535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH4)) = q11EdgeS002G001082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 3 2 q11EdgeS002G001082P01AtanH4 q11EdgeS002G001082P01AtanH3 q11EdgeS002G001082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8fc6abf9ff89efe : q11EdgeS002G001082P01AtanH2 = N3.frac (2723390198656356622891562610542801011639120483509708556595173789984469491) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanH2_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 2 4 = q11EdgeS002G001082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH2 = N3.frac (2723390198656356622891562610542801011639120483509708556595173789984469491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8fc6abf9ff89efe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH3 = N3.frac (9008096666691288278132218590319480242556452609535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2836fd11785622d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1507743205288890324769 : Int) * (9008096666691288278132218590319480242556452609535 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1940270934541327386520142183780213506303733893952903849837160528010345 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH3) = N3.frac (-1940270934541327386520142183780213506303733893952903849837160528010345) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1940270934541327386520142183780213506303733893952903849837160528010345 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2723390198656356622891562610542801011639120483509708556595173789984469491 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH3)) = N3.frac (2723390198656356622891562610542801011639120483509708556595173789984469491) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2723390198656356622891562610542801011639120483509708556595173789984469491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2723390198656356622891562610542801011639120483509708556595173789984469491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH3)) = q11EdgeS002G001082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 2 3 q11EdgeS002G001082P01AtanH3 q11EdgeS002G001082P01AtanH2 q11EdgeS002G001082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_096dbc777b98dd70 : q11EdgeS002G001082P01AtanH1 = N3.frac (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanH1_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 1 5 = q11EdgeS002G001082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH1 = N3.frac (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_096dbc777b98dd70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH2 = N3.frac (2723390198656356622891562610542801011639120483509708556595173789984469491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e8fc6abf9ff89efe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1507743205288890324769 : Int) * (2723390198656356622891562610542801011639120483509708556595173789984469491 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4106173067374482907184047270091397169395617068815444893243371231522498903631668645721162122579 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH2) = N3.frac (-4106173067374482907184047270091397169395617068815444893243371231522498903631668645721162122579) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4106173067374482907184047270091397169395617068815444893243371231522498903631668645721162122579 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH2)) = N3.frac (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH2)) = q11EdgeS002G001082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 1 4 q11EdgeS002G001082P01AtanH2 q11EdgeS002G001082P01AtanH1 q11EdgeS002G001082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ef66304a5e67a8c : q11EdgeS002G001082P01AtanH0 = N3.frac (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanH0_exact : hsum (-q11EdgeS002G001082P01AtanDown ^ 2) 0 6 = q11EdgeS002G001082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge8 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (-1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P01AtanH0 = N3.frac (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ef66304a5e67a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P01AtanH1 = N3.frac (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_096dbc777b98dd70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1507743205288890324769 : Int) * (1372604221178524593636482286784502739195628782106370910736685790060142558728421810861266120473261 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2069534688032769627216356685786092422881987254965701632560772972489931951187273361533361623450804918087562050270501709 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH1) = N3.frac (-2069534688032769627216356685786092422881987254965701632560772972489931951187273361533361623450804918087562050270501709) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2069534688032769627216356685786092422881987254965701632560772972489931951187273361533361623450804918087562050270501709 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH1)) = N3.frac (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P01AtanDown ^ 2)) * q11EdgeS002G001082P01AtanH1)) = q11EdgeS002G001082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P01AtanDown ^ 2) 0 5 q11EdgeS002G001082P01AtanH1 q11EdgeS002G001082P01AtanH0 q11EdgeS002G001082P01AtanH1_exact hBridge33
theorem q11EdgeS002G001082P01AtanP0_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a20a01ff350fbe7f : q11EdgeS002G001082P01AtanP1 = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP1_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP1 = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a20a01ff350fbe7f
  have hBridge2 : q11EdgeS002G001082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP0 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1507743205288890324769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1507743205288890324769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP0 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 0 q11EdgeS002G001082P01AtanP0 q11EdgeS002G001082P01AtanP1 q11EdgeS002G001082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11aa787514db57e4 : q11EdgeS002G001082P01AtanP2 = N3.frac (2273289573094816873404863509035138294903361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP2_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP2 = N3.frac (2273289573094816873404863509035138294903361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_11aa787514db57e4
  have hBridge2 : q11EdgeS002G001082P01AtanP1 = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a20a01ff350fbe7f
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1507743205288890324769 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2273289573094816873404863509035138294903361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP1 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (2273289573094816873404863509035138294903361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2273289573094816873404863509035138294903361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2273289573094816873404863509035138294903361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP1 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 1 q11EdgeS002G001082P01AtanP1 q11EdgeS002G001082P01AtanP2 q11EdgeS002G001082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52ac99af5d66db19 : q11EdgeS002G001082P01AtanP3 = N3.frac (3427536907487792324660871180688698048325106747259465856759648609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP3_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP3 = N3.frac (3427536907487792324660871180688698048325106747259465856759648609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52ac99af5d66db19
  have hBridge2 : q11EdgeS002G001082P01AtanP2 = N3.frac (2273289573094816873404863509035138294903361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_11aa787514db57e4
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2273289573094816873404863509035138294903361 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3427536907487792324660871180688698048325106747259465856759648609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP2 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (3427536907487792324660871180688698048325106747259465856759648609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3427536907487792324660871180688698048325106747259465856759648609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3427536907487792324660871180688698048325106747259465856759648609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP2 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 2 q11EdgeS002G001082P01AtanP2 q11EdgeS002G001082P01AtanP3 q11EdgeS002G001082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e27b1a8b9e158d3 : q11EdgeS002G001082P01AtanP4 = N3.frac (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP4_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP4 = N3.frac (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e27b1a8b9e158d3
  have hBridge2 : q11EdgeS002G001082P01AtanP3 = N3.frac (3427536907487792324660871180688698048325106747259465856759648609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52ac99af5d66db19
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3427536907487792324660871180688698048325106747259465856759648609 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP3 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP3 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 3 q11EdgeS002G001082P01AtanP3 q11EdgeS002G001082P01AtanP4 q11EdgeS002G001082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa495a525072c6a2 : q11EdgeS002G001082P01AtanP5 = N3.frac (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP5_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP5 = N3.frac (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa495a525072c6a2
  have hBridge2 : q11EdgeS002G001082P01AtanP4 = N3.frac (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e27b1a8b9e158d3
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5167845483141614748320464684637816265834571789348528562171243800476213565628329096321 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP4 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP4 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 4 q11EdgeS002G001082P01AtanP4 q11EdgeS002G001082P01AtanP5 q11EdgeS002G001082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_393c94c75ed444a0 : q11EdgeS002G001082P01AtanP6 = N3.frac (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanP6_exact : (q11EdgeS002G001082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P01AtanP6 = N3.frac (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_393c94c75ed444a0
  have hBridge2 : q11EdgeS002G001082P01AtanP5 = N3.frac (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa495a525072c6a2
  have hBridge3 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38829669137 : Int) * (38829669137 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1507743205288890324769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P01AtanDown ^ 2) = (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanDown) := pow_two q11EdgeS002G001082P01AtanDown
  have hBridge10 : (q11EdgeS002G001082P01AtanDown ^ 2) = N3.frac (1507743205288890324769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7791783913189652249488756589766514600884563175650835599415054757824309997017185924315549736987985973074849 : Int) * (1507743205288890324769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P01AtanP5 * (q11EdgeS002G001082P01AtanDown ^ 2)) = N3.frac (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P01AtanP5 * (q11EdgeS002G001082P01AtanDown ^ 2)) = q11EdgeS002G001082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P01AtanDown ^ 2) 5 q11EdgeS002G001082P01AtanP5 q11EdgeS002G001082P01AtanP6 q11EdgeS002G001082P01AtanP5_exact hBridge19
def q11EdgeS002G001082P01AtanSeries : QI := ⟨((190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Rat) / (6435 * 2 ^ 507)), ((190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G001082P01AtanShifted : QI := ⟨((190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Rat) / (6435 * 2 ^ 507)), ((190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G001082P01AtanPositive : QI := ⟨((77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Rat) / (122737884521484375 * 2 ^ 507)), ((77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G001082P01AtanValue : QI := ⟨((1649578242543 : Rat) / 1099511627776), ((1649578242545 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0f8001dbc6750581 : q11EdgeS002G001082P01AtanSeries.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_649990208b996fff : q11EdgeS002G001082P01AtanSeries.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanSeries_exact : atser q11EdgeS002G001082P01AtanRatio = q11EdgeS002G001082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P01AtanRatio q11EdgeS002G001082P01AtanDown q11EdgeS002G001082P01AtanUp q11EdgeS002G001082P01AtanH0 q11EdgeS002G001082P01AtanP6 q11EdgeS002G001082P01AtanSeries
    q11EdgeS002G001082P01AtanDown_exact q11EdgeS002G001082P01AtanUp_exact q11EdgeS002G001082P01AtanH0_exact q11EdgeS002G001082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01AtanDown = N3.frac (38829669137) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G001082P01AtanUp = N3.frac (77659338275) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P01AtanH0 = N3.frac (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ef66304a5e67a8c
  have hBridge7 : q11EdgeS002G001082P01AtanP6 = N3.frac (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_393c94c75ed444a0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38829669137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38829669137 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (38829669137 : Int) * (1246186021613744331817783633686763592922044152833379648808041162074014533769844358808070593331303322582666412682649429171 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (48388990902416023216193680268710637809500329488225592852725494748410977051612369760503292824393786640873717135709977915271846195427 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) = N3.frac (48388990902416023216193680268710637809500329488225592852725494748410977051612369760503292824393786640873717135709977915271846195427) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38829669137 : Int) * (11748009252190979040690865813164413231448624422411490698082618675073765937232015904490042654733147635094148335763854617155634881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) = N3.frac (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat)) = N3.frac (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((48388990902416023216193680268710637809500329488225592852725494748410977051612369760503292824393786640873717135709977915271846195427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) - ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat))) = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((48388990902416023216193680268710637809500329488225592852725494748410977051612369760503292824393786640873717135709977915271846195427 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (456171312280990508486127979423238624759895089536015911473501243443651640411299887174870148994305249697279789722509658947923106464406367697 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (190120776582841633642673457508121000168366751464654847914327235967387287289476475859078497320267601007068657317609338294088982798348139393252340131301545759 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) + ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat))) = N3.frac (190120776582841633642673457508121000168366751464654847914327235967387287289476475859078497320267601007068657317609338294088982798348139393252340131301545759) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77659338275 : Int) * 549755813888 - (38829669137 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G001082P01AtanUp - q11EdgeS002G001082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((190120776582841633642673457508121000168366751464654847914327235967387287289476475859078497320267601007068657317609338294088982798348139393252340131301545759 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) + ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P01AtanUp - q11EdgeS002G001082P01AtanDown)) = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P01AtanSeries.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f8001dbc6750581
  have hBridge52 : q11EdgeS002G001082P01AtanSeries.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_649990208b996fff
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) - ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat))) = q11EdgeS002G001082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanH0) + ((q11EdgeS002G001082P01AtanDown * q11EdgeS002G001082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P01AtanUp - q11EdgeS002G001082P01AtanDown)) = q11EdgeS002G001082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_113f6b8cd9761d1d : q11EdgeS002G001082P01AtanShifted.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f39d49013f342de9 : q11EdgeS002G001082P01AtanShifted.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanShifted_exact : atanS q11EdgeS002G001082P01AtanReduced = q11EdgeS002G001082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P01AtanReduced q11EdgeS002G001082P01AtanRatio q11EdgeS002G001082P01AtanIndex q11EdgeS002G001082P01AtanSeries q11EdgeS002G001082P01AtanShifted
    q11EdgeS002G001082P01AtanIndex_exact q11EdgeS002G001082P01AtanRatio_exact q11EdgeS002G001082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01AtanSeries.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0f8001dbc6750581
  have hBridge5 : q11EdgeS002G001082P01AtanSeries.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_649990208b996fff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P01AtanSeries.lo) = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P01AtanSeries.hi) = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P01AtanShifted.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_113f6b8cd9761d1d
  have hBridge17 : q11EdgeS002G001082P01AtanShifted.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f39d49013f342de9
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P01AtanSeries.lo) = q11EdgeS002G001082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P01AtanSeries.hi) = q11EdgeS002G001082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6894a5f5290f6056 : q11EdgeS002G001082P01AtanPositive.lo = N3.frac (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_892bc951b866b6bd : q11EdgeS002G001082P01AtanPositive.hi = N3.frac (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G001082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P01AtanPositive_exact : atanP q11EdgeS002G001082P01AtanMagnitude = q11EdgeS002G001082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P01AtanMagnitude q11EdgeS002G001082P01AtanReduced q11EdgeS002G001082P01AtanShifted q11EdgeS002G001082P01AtanPositive
    q11EdgeS002G001082P01AtanReduced_exact q11EdgeS002G001082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01AtanMagnitude = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51190711525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51190711524999999999 rfl
  have hInt7 : (1 : Int) * 51190711525000000000 < (724765157753461874729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673574446228461874728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P01AtanShifted.lo = N3.frac (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_113f6b8cd9761d1d
  have hBridge24 : q11EdgeS002G001082P01AtanShifted.hi = N3.frac (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f39d49013f342de9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (190120776585293837246345748768978004339963312155266692280544165820387613831857978195419463111951459621962892038607078321160058435351582718874437313423857439 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P01AtanShifted.hi) = N3.frac (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (190120776582841182033074299327517598901667122458416335618188595311634928523245466643954490133379297885621152955412137987097157513785780949376940368997525729 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P01AtanShifted.lo) = N3.frac (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P01AtanPositive.lo = N3.frac (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6894a5f5290f6056
  have hBridge46 : q11EdgeS002G001082P01AtanPositive.hi = N3.frac (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_892bc951b866b6bd
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P01AtanShifted.hi) = q11EdgeS002G001082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P01AtanShifted.lo) = q11EdgeS002G001082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P01AtanValue_exact : atanI q11EdgeS002G001082P01AtanArgument = q11EdgeS002G001082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P01AtanArgument q11EdgeS002G001082P01AtanMagnitude q11EdgeS002G001082P01AtanPositive q11EdgeS002G001082P01AtanValue
    q11EdgeS002G001082P01AtanMagnitude_exact q11EdgeS002G001082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01AtanArgument = N3.frac (724765157753461874729) (51190711525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51190711525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51190711524999999999 rfl
  have hInt7 : (0 : Int) * 51190711525000000000 ≤ (724765157753461874729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724765157753461874729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P01AtanPositive.lo = N3.frac (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6894a5f5290f6056
  have hBridge10 : q11EdgeS002G001082P01AtanPositive.hi = N3.frac (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_892bc951b866b6bd
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1649578242543 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26761387295758948229656548522391558926705358783335857062039749438653280904684768016179533955075923747517606215019149376182708204000711274060685922527975106028751896444928 rfl
  have hInt13 : (77154192178814422633691459661987479058646967252311704221814161620543988529023885094700075888694206217491166504470286812365322076909190595051824752095522543854470109277853 : Int) * 1099511627776 < ((1649578242543 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24665049622726581393231331602329145527674747579669811688753658651431242971936522903434340664350817588580918717502454766747743568149612222761015920825624893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P01AtanPositive.lo) = N3.frac (1649578242543) 1099511627776 := root129_rdn_cert (1649578242543 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1649578242545 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26770858518219712832163420756822765132984542432077705748065346332343798382939597681200387483190186670424780789289324456234647214303366850995018320850623887170034410192895 rfl
  have hInt17 : (77154192178861203319626529343556003917422268425412464510259531133315145666658553420540684302498931357551076298923525185451738562533060398784541451577198762130509770838371 : Int) * 1099511627776 ≤ (1649578242545 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24655578400265816790724459367897939321395563930927963002728061757740725493681693238413487136236554665673744143232279686695804557846956645826683522502976112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G001082P01AtanPositive.hi) = N3.frac (1649578242545) 1099511627776 := root129_rup_cert (1649578242545 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P01AtanValue.lo = N3.frac (1649578242543) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G001082P01AtanValue.hi = N3.frac (1649578242545) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649578242543 : Int) * 1099511627776 = (1649578242543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P01AtanPositive.lo) = q11EdgeS002G001082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649578242545 : Int) * 1099511627776 = (1649578242545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P01AtanPositive.hi) = q11EdgeS002G001082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P01 : EV := ⟨⟨((-208637803593 : Rat) / 549755813888), ((-417275607183 : Rat) / 1099511627776)⟩, ⟨((1553148044621 : Rat) / 2199023255552), ((1553148044623 : Rat) / 2199023255552)⟩, ⟨((1649578242543 : Rat) / 1099511627776), ((1649578242545 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G001082P01AtU_exact : edge q11EdgeS002G001082P01U q11EdgeS002G001082Y = q11EdgeS002G001082P01 := by
  refine q11Edge082_exact q11EdgeS002G001082P01U q11EdgeS002G001082Y q11EdgeS002G001082P01LogArgument q11EdgeS002G001082P01AtanArgument q11EdgeS002G001082P01LogValue q11EdgeS002G001082P01AtanValue q11EdgeS002G001082P01
    q11EdgeS002G001082P01LogArgument_exact q11EdgeS002G001082P01AtanArgument_exact q11EdgeS002G001082P01LogValue_exact q11EdgeS002G001082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P01U = N3.frac (5073356104274233123103) (2509794165509837922500) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (2509794165509837922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509794165509837922499 rfl
  have hInt18 : (0 : Int) * 2509794165509837922500 ≤ (5073356104274233123103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073356104274233123103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P01LogValue.lo = N3.frac (1553148044621) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082P01LogValue.hi = N3.frac (1553148044623) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1553148044621 : Int) * (2199023255552 : Int) = (1553148044621 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) = N3.frac (1553148044621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1553148044623 : Int) * (2199023255552 : Int) = (1553148044623 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) = N3.frac (1553148044623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P01AtanValue.lo = N3.frac (1649578242543) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G001082P01AtanValue.hi = N3.frac (1649578242545) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1553148044621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645875210931 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) - (1 : Rat)) = N3.frac (-645875210931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5073356104274233123103 : Int) * (-645875210931 : Int) * (5519095736604858902219818270720000 : Int) = (-3276754943976196749052417014238893 : Int) * 2509794165509837922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3276754943976196749052417014238893) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (1649578242543 : Int) * (8623587088445092034718466048 : Int) = (1847192461448582399551640625 : Int) * 1003917666203935169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.lo) = N3.frac (1847192461448582399551640625) (8623587088445092034718466048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3276754943976196749052417014238893 : Int) * 8623587088445092034718466048 + (1847192461448582399551640625 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-2094551768649104013339367014238893 : Int) * 5519095736604858902219818270720000 * 8623587088445092034718466048 := rfl
  have hBridge57 : ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.lo)) = N3.frac (-2094551768649104013339367014238893) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1553148044623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645875210929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) - (1 : Rat)) = N3.frac (-645875210929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5073356104274233123103 : Int) * (-645875210929 : Int) * (5519095736604858902219818270720000 : Int) = (-3276754943966050036843868547992687 : Int) * 2509794165509837922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3276754943966050036843868547992687) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (1649578242545 : Int) * (8623587088445092034718466048 : Int) = (1847192461450821993180859375 : Int) * 1003917666203935169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.hi) = N3.frac (1847192461450821993180859375) (8623587088445092034718466048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3276754943966050036843868547992687 : Int) * 8623587088445092034718466048 + (1847192461450821993180859375 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-2094551768637523961208118547992687 : Int) * 5519095736604858902219818270720000 * 8623587088445092034718466048 := rfl
  have hBridge77 : ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.hi)) = N3.frac (-2094551768637523961208118547992687) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-417275607186 : Int) * 5519095736604858902219818270720000 ≤ (-2094551768649104013339367014238893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 980306310930228829978313235628032 rfl
  have hInt80 : (-2094551768649104013339367014238893 : Int) * 1099511627776 < ((-417275607186 : Int)+1) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4538789425674630072241505035091967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.lo))) = N3.frac (-417275607186) 1099511627776 := root129_rdn_cert (-417275607186 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-417275607183 : Int)-1) * 5519095736604858902219818270720000 < (-2094551768637523961208118547992687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2674516806280450143008028138405887 rfl
  have hInt84 : (-2094551768637523961208118547992687 : Int) * 1099511627776 ≤ (-417275607183 : Int) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2844578930324408759211790132314112 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.hi))) = N3.frac (-417275607183) 1099511627776 := root129_rup_cert (-417275607183 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P01.g.lo = N3.frac (-208637803593) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-417275607186 : Int) * 549755813888 = (-208637803593 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.lo))) = q11EdgeS002G001082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P01.g.hi = N3.frac (-417275607183) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-417275607183 : Int) * 1099511627776 = (-417275607183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P01AtanValue.hi))) = q11EdgeS002G001082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P01.l.lo = N3.frac (1553148044621) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1553148044621 : Int) * 2199023255552 = (1553148044621 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.lo) = q11EdgeS002G001082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P01.l.hi = N3.frac (1553148044623) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1553148044623 : Int) * 2199023255552 = (1553148044623 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P01LogValue.hi) = q11EdgeS002G001082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P01.a.lo = N3.frac (1649578242543) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649578242543 : Int) * 1099511627776 = (1649578242543 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G001082P01AtanValue.lo = q11EdgeS002G001082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P01.a.hi = N3.frac (1649578242545) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649578242545 : Int) * 1099511627776 = (1649578242545 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G001082P01AtanValue.hi = q11EdgeS002G001082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P01_exact : edge (q11EdgeS002G001082X - pinnedEdge 1) q11EdgeS002G001082Y = q11EdgeS002G001082P01 := by
  rw [q11EdgeS002G001082P01U_exact]
  exact q11EdgeS002G001082P01AtU_exact

end Li2Lean.P0.Q11Data
end
