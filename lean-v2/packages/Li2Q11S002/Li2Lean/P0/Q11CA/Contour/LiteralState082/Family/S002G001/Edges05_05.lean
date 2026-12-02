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
def q11EdgeS002G001082P05U : Rat := ((3818459021519314161853 : Rat) / 2509794165509837922500)
def q11EdgeS002G001082P05LogArgument : Rat := ((14709033257397590756846596050527083880393609 : Rat) / 6299066753227223711232379132219116006250000)
def q11EdgeS002G001082P05AtanArgument : Rat := ((6482952498334998577 : Rat) / 608378575000000000)
theorem q11EdgeS002G001082P05U_exact : q11EdgeS002G001082X - pinnedEdge 5 = q11EdgeS002G001082P05U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (28 : Int) * 5019588331019675845000) * (2509794165509837922500 : Int) = (3818459021519314161853 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 5) = N3.frac (3818459021519314161853) (2509794165509837922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P05U = N3.frac (3818459021519314161853) (2509794165509837922500) := rfl
  have hInt9 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3818459021519314161853 : Int) * 2509794165509837922500 = (3818459021519314161853 : Int) * 2509794165509837922500 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 5) = q11EdgeS002G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P05LogArgument_exact : q11EdgeS002G001082P05U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P05LogArgument := by
  have hBridge1 : q11EdgeS002G001082P05U = N3.frac (3818459021519314161853) (2509794165509837922500) := rfl
  have hInt2 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3818459021519314161853 : Int) * (3818459021519314161853 : Int) * (6299066753227223711232379132219116006250000 : Int) = (14580629299022238133390971050527083880393609 : Int) * 2509794165509837922500 * 2509794165509837922500 := rfl
  have hBridge6 : (q11EdgeS002G001082P05U * q11EdgeS002G001082P05U) = N3.frac (14580629299022238133390971050527083880393609) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05U ^ 2) = (q11EdgeS002G001082P05U * q11EdgeS002G001082P05U) := pow_two q11EdgeS002G001082P05U
  have hBridge8 : (q11EdgeS002G001082P05U ^ 2) = N3.frac (14580629299022238133390971050527083880393609) (6299066753227223711232379132219116006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14580629299022238133390971050527083880393609 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 6299066753227223711232379132219116006250000) * (6299066753227223711232379132219116006250000 : Int) = (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P05U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P05LogArgument = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := rfl
  have hInt23 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 = (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P05U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P05AtanArgument_exact : q11EdgeS002G001082P05U / q11EdgeS002G001082Y = q11EdgeS002G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P05U = N3.frac (3818459021519314161853) (2509794165509837922500) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3818459021519314161853 : Int) * 1003917666203935169 * (608378575000000000 : Int) = (6482952498334998577 : Int) * 2509794165509837922500 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P05U / q11EdgeS002G001082Y) = N3.frac (6482952498334998577) (608378575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P05AtanArgument = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hInt10 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6482952498334998577 : Int) * 608378575000000000 = (6482952498334998577 : Int) * 608378575000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P05U / q11EdgeS002G001082Y) = q11EdgeS002G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P05LogK : Int := 1
def q11EdgeS002G001082P05LogDown : Rat := ((1283741999683 : Rat) / 1099511627776)
def q11EdgeS002G001082P05LogUp : Rat := ((320935499921 : Rat) / 274877906944)
def q11EdgeS002G001082P05LogY : Rat := ((184230371907 : Rat) / 2383253627459)
theorem q11EdgeS002G001082P05LogK_exact : logRed q11EdgeS002G001082P05LogArgument = q11EdgeS002G001082P05LogK := by
  have hBridge1 : q11EdgeS002G001082P05LogArgument = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := rfl
  have hInt2 : (6299066753227223711232379132219116006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-158559717534567012907555613130039497366711 : Int) * 14709033257397590756846596050527083880393609 + (370254872645161096896226108131868394368271 : Int) * 6299066753227223711232379132219116006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P05LogArgument.num = (14709033257397590756846596050527083880393609 : Int) ∧ q11EdgeS002G001082P05LogArgument.den = (6299066753227223711232379132219116006250000 : Nat) := N3.canonical hInt2 (-158559717534567012907555613130039497366711) (370254872645161096896226108131868394368271) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14709033257397590756846596050527083880393609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14709033257397590756846596050527083880393609 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14709033257397590756846596050527083880393609 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6299066753227223711232379132219116006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6299066753227223711232379132219116006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6299066753227223711232379132219116006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12598133506454447422464758264438232012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14709033257397590756846596050527083880393609 : Int) * 1 * (12598133506454447422464758264438232012500000 : Int) = (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P05LogArgument / pow2z (1 : Int)) = N3.frac (14709033257397590756846596050527083880393609) (12598133506454447422464758264438232012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12598133506454447422464758264438232012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12598133506454447422464758264438232012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14709033257397590756846596050527083880393609 : Int) * 3 ≤ (4 : Int) * 12598133506454447422464758264438232012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6265434253625017419319244906171676408819173 rfl
  have hBridge42 : (q11EdgeS002G001082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12598133506454447422464758264438232012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12598133506454447422464758264438232012499999 rfl
  have hInt45 : (2 : Int) * 12598133506454447422464758264438232012500000 ≤ (14709033257397590756846596050527083880393609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18930832759283877425610271622704787616180827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14709033257397590756846596050527083880393609 : Int) - (Nat.log2 6299066753227223711232379132219116006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G001082P05LogDown_exact : rdn (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK) = q11EdgeS002G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogArgument = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := rfl
  have hInt10 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12598133506454447422464758264438232012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14709033257397590756846596050527083880393609 : Int) * 1 * (12598133506454447422464758264438232012500000 : Int) = (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK) = N3.frac (14709033257397590756846596050527083880393609) (12598133506454447422464758264438232012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12598133506454447422464758264438232012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283741999683 : Int) * 12598133506454447422464758264438232012500000 ≤ (14709033257397590756846596050527083880393609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3307685217398769254630269742212071139783584 rfl
  have hInt18 : (14709033257397590756846596050527083880393609 : Int) * 1099511627776 < ((1283741999683 : Int)+1) * 12598133506454447422464758264438232012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9290448289055678167834488522226160872716415 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK)) = N3.frac (1283741999683) 1099511627776 := root129_rdn_cert (1283741999683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P05LogDown = N3.frac (1283741999683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283741999683 : Int) * 1099511627776 = (1283741999683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK)) = q11EdgeS002G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P05LogUp_exact : rup (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK) = q11EdgeS002G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogArgument = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := rfl
  have hInt10 : (6299066753227223711232379132219116006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12598133506454447422464758264438232012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14709033257397590756846596050527083880393609 : Int) * 1 * (12598133506454447422464758264438232012500000 : Int) = (14709033257397590756846596050527083880393609 : Int) * 6299066753227223711232379132219116006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK) = N3.frac (14709033257397590756846596050527083880393609) (12598133506454447422464758264438232012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12598133506454447422464758264438232012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283741999684 : Int)-1) * 12598133506454447422464758264438232012500000 < (14709033257397590756846596050527083880393609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3307685217398769254630269742212071139783583 rfl
  have hInt18 : (14709033257397590756846596050527083880393609 : Int) * 1099511627776 ≤ (1283741999684 : Int) * 12598133506454447422464758264438232012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9290448289055678167834488522226160872716416 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK)) = N3.frac (1283741999684) 1099511627776 := root129_rup_cert (1283741999684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P05LogUp = N3.frac (320935499921) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283741999684 : Int) * 274877906944 = (320935499921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P05LogArgument / pow2z q11EdgeS002G001082P05LogK)) = q11EdgeS002G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P05LogY_exact : logCoordinate q11EdgeS002G001082P05LogDown = q11EdgeS002G001082P05LogY := by
  have hBridge1 : q11EdgeS002G001082P05LogDown = N3.frac (1283741999683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1283741999683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (184230371907 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P05LogDown - (1 : Rat)) = N3.frac (184230371907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1283741999683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2383253627459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P05LogDown + (1 : Rat)) = N3.frac (2383253627459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184230371907 : Int) * 1099511627776 * (2383253627459 : Int) = (184230371907 : Int) * 1099511627776 * (2383253627459 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P05LogDown - (1 : Rat)) / (q11EdgeS002G001082P05LogDown + (1 : Rat))) = N3.frac (184230371907) (2383253627459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P05LogDown = ((q11EdgeS002G001082P05LogDown - (1 : Rat)) / (q11EdgeS002G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P05LogDown = N3.frac (184230371907) (2383253627459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt23 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184230371907 : Int) * 2383253627459 = (184230371907 : Int) * 2383253627459 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P05LogDown = q11EdgeS002G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P05LogH0 : Rat := ((2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972 : Rat) / 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385)
def q11EdgeS002G001082P05LogH1 : Rat := ((402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089 : Rat) / 1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755)
def q11EdgeS002G001082P05LogH2 : Rat := ((14170026811534085794526488537944393927212627877289363010877840891659466081632 : Rat) / 70547610069851847645101810101229175507521093547168426410223121395430949357785)
def q11EdgeS002G001082P05LogH3 : Rat := ((356531043484612813397544569144593854611116614245735 : Rat) / 2484115450601560640363454751483920682465207239413597)
def q11EdgeS002G001082P05LogH4 : Rat := ((62784343850158225360113332 : Rat) / 562309887426851713920871419)
def q11EdgeS002G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P05LogP1 : Rat := ((33940829932991534816649 : Rat) / 5679897852796481958796681)
def q11EdgeS002G001082P05LogP2 : Rat := ((1151979936540254153792064163568363166047589201 : Rat) / 32261239618202086238486425343947021850197496615761)
def q11EdgeS002G001082P05LogP3 : Rat := ((39099155112331146921073790224693719462929302207164805832422007407449 : Rat) / 183240545635978825052212493769426429889665178044593315351228886741379089241)
def q11EdgeS002G001082P05LogP4 : Rat := ((1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401 : Rat) / 1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121)
def q11EdgeS002G001082P05LogP5 : Rat := ((45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249 : Rat) / 5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401)
def q11EdgeS002G001082P05LogP6 : Rat := ((1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601 : Rat) / 33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081)
theorem q11EdgeS002G001082P05LogH6_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 6 0 = q11EdgeS002G001082P05LogH6 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P05LogH5_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 5 1 = q11EdgeS002G001082P05LogH5 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5679897852796481958796681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH6)) = q11EdgeS002G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 5 0 q11EdgeS002G001082P05LogH6 q11EdgeS002G001082P05LogH5 q11EdgeS002G001082P05LogH6_exact hBridge32
theorem q11EdgeS002G001082P05LogH4_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 4 2 = q11EdgeS002G001082P05LogH4 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH4 = N3.frac (62784343850158225360113332) (562309887426851713920871419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62478876380761301546763491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (1 : Int) * (62478876380761301546763491 : Int) = (33940829932991534816649 : Int) * 5679897852796481958796681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH5) = N3.frac (33940829932991534816649) (62478876380761301546763491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62478876380761301546763491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562309887426851713920871419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62478876380761301546763491 + (33940829932991534816649 : Int) * 9) * (562309887426851713920871419 : Int) = (62784343850158225360113332 : Int) * 9 * 62478876380761301546763491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH5)) = N3.frac (62784343850158225360113332) (562309887426851713920871419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562309887426851713920871419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562309887426851713920871419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62784343850158225360113332 : Int) * 562309887426851713920871419 = (62784343850158225360113332 : Int) * 562309887426851713920871419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH5)) = q11EdgeS002G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 4 1 q11EdgeS002G001082P05LogH5 q11EdgeS002G001082P05LogH4 q11EdgeS002G001082P05LogH5_exact hBridge32
theorem q11EdgeS002G001082P05LogH3_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 3 3 = q11EdgeS002G001082P05LogH3 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH3 = N3.frac (356531043484612813397544569144593854611116614245735) (2484115450601560640363454751483920682465207239413597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH4 = N3.frac (62784343850158225360113332) (562309887426851713920871419) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562309887426851713920871419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354873635800222948623350678783417240352172462773371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (62784343850158225360113332 : Int) * (354873635800222948623350678783417240352172462773371 : Int) = (236772526341409253456270051596659179849164496052 : Int) * 5679897852796481958796681 * 562309887426851713920871419 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH4) = N3.frac (236772526341409253456270051596659179849164496052) (354873635800222948623350678783417240352172462773371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354873635800222948623350678783417240352172462773371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2484115450601560640363454751483920682465207239413597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354873635800222948623350678783417240352172462773371 + (236772526341409253456270051596659179849164496052 : Int) * 7) * (2484115450601560640363454751483920682465207239413597 : Int) = (356531043484612813397544569144593854611116614245735 : Int) * 7 * 354873635800222948623350678783417240352172462773371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH4)) = N3.frac (356531043484612813397544569144593854611116614245735) (2484115450601560640363454751483920682465207239413597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2484115450601560640363454751483920682465207239413597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2484115450601560640363454751483920682465207239413597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356531043484612813397544569144593854611116614245735 : Int) * 2484115450601560640363454751483920682465207239413597 = (356531043484612813397544569144593854611116614245735 : Int) * 2484115450601560640363454751483920682465207239413597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH4)) = q11EdgeS002G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 3 2 q11EdgeS002G001082P05LogH4 q11EdgeS002G001082P05LogH3 q11EdgeS002G001082P05LogH4_exact hBridge32
theorem q11EdgeS002G001082P05LogH2_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 2 4 = q11EdgeS002G001082P05LogH2 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH2 = N3.frac (14170026811534085794526488537944393927212627877289363010877840891659466081632) (70547610069851847645101810101229175507521093547168426410223121395430949357785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH3 = N3.frac (356531043484612813397544569144593854611116614245735) (2484115450601560640363454751483920682465207239413597) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2484115450601560640363454751483920682465207239413597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14109522013970369529020362020245835101504218709433685282044624279086189871557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (356531043484612813397544569144593854611116614245735 : Int) * (14109522013970369529020362020245835101504218709433685282044624279086189871557 : Int) = (12100959512743253101225303539711765141681833571135545766643322514655242015 : Int) * 5679897852796481958796681 * 2484115450601560640363454751483920682465207239413597 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH3) = N3.frac (12100959512743253101225303539711765141681833571135545766643322514655242015) (14109522013970369529020362020245835101504218709433685282044624279086189871557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14109522013970369529020362020245835101504218709433685282044624279086189871557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70547610069851847645101810101229175507521093547168426410223121395430949357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14109522013970369529020362020245835101504218709433685282044624279086189871557 + (12100959512743253101225303539711765141681833571135545766643322514655242015 : Int) * 5) * (70547610069851847645101810101229175507521093547168426410223121395430949357785 : Int) = (14170026811534085794526488537944393927212627877289363010877840891659466081632 : Int) * 5 * 14109522013970369529020362020245835101504218709433685282044624279086189871557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH3)) = N3.frac (14170026811534085794526488537944393927212627877289363010877840891659466081632) (70547610069851847645101810101229175507521093547168426410223121395430949357785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70547610069851847645101810101229175507521093547168426410223121395430949357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70547610069851847645101810101229175507521093547168426410223121395430949357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14170026811534085794526488537944393927212627877289363010877840891659466081632 : Int) * 70547610069851847645101810101229175507521093547168426410223121395430949357785 = (14170026811534085794526488537944393927212627877289363010877840891659466081632 : Int) * 70547610069851847645101810101229175507521093547168426410223121395430949357785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH3)) = q11EdgeS002G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 2 3 q11EdgeS002G001082P05LogH3 q11EdgeS002G001082P05LogH2 q11EdgeS002G001082P05LogH3_exact hBridge32
theorem q11EdgeS002G001082P05LogH1_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 1 5 = q11EdgeS002G001082P05LogH1 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH1 = N3.frac (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089) (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH2 = N3.frac (14170026811534085794526488537944393927212627877289363010877840891659466081632) (70547610069851847645101810101229175507521093547168426410223121395430949357785) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70547610069851847645101810101229175507521093547168426410223121395430949357785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (14170026811534085794526488537944393927212627877289363010877840891659466081632 : Int) * (400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585 : Int) = (480942470156208696909606507772207660456581884297856637138761838355277938095642704383620219586691168 : Int) * 5679897852796481958796681 * 70547610069851847645101810101229175507521093547168426410223121395430949357785 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH2) = N3.frac (480942470156208696909606507772207660456581884297856637138761838355277938095642704383620219586691168) (400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585 + (480942470156208696909606507772207660456581884297856637138761838355277938095642704383620219586691168 : Int) * 3) * (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 : Int) = (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089 : Int) * 3 * 400703218955674978054505086435631515177418616171466410936903664005888603938431302352540763508339511585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH2)) = N3.frac (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089) (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089 : Int) * 1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 = (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089 : Int) * 1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH2)) = q11EdgeS002G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 1 4 q11EdgeS002G001082P05LogH2 q11EdgeS002G001082P05LogH1 q11EdgeS002G001082P05LogH2_exact hBridge32
theorem q11EdgeS002G001082P05LogH0_exact : hsum (q11EdgeS002G001082P05LogY ^ 2) 0 6 = q11EdgeS002G001082P05LogH0 := by
  have hBridge1 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt2 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge6 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge8 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P05LogH0 = N3.frac (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972) (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P05LogH1 = N3.frac (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089) (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755) := rfl
  have hInt19 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33940829932991534816649 : Int) * (402146046366143604145233905958948138158788361824359980848319949520954437752718230465691624167099585089 : Int) * (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) = (4549723522646069492444229560590029556055899716850552501169705446455250504904546074924214976952849145889004062795781863115587 : Int) * 5679897852796481958796681 * 1202109656867024934163515259306894545532255848514399232810710992017665811815293907057622290525018534755 := rfl
  have hBridge23 : ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH1) = N3.frac (4549723522646069492444229560590029556055899716850552501169705446455250504904546074924214976952849145889004062795781863115587) (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 + (4549723522646069492444229560590029556055899716850552501169705446455250504904546074924214976952849145889004062795781863115587 : Int) * 1) * (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) = (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972 : Int) * 1 * 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH1)) = N3.frac (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972) (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972 : Int) * 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 = (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972 : Int) * 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P05LogY ^ 2) * q11EdgeS002G001082P05LogH1)) = q11EdgeS002G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 0 5 q11EdgeS002G001082P05LogH1 q11EdgeS002G001082P05LogH0 q11EdgeS002G001082P05LogH1_exact hBridge32
theorem q11EdgeS002G001082P05LogP0_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P05LogP0 := by
  have hBridge1 : q11EdgeS002G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P05LogP1_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P05LogP1 := by
  have hBridge1 : q11EdgeS002G001082P05LogP1 = N3.frac (33940829932991534816649) (5679897852796481958796681) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33940829932991534816649 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 1 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP0 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33940829932991534816649 : Int) * 5679897852796481958796681 = (33940829932991534816649 : Int) * 5679897852796481958796681 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP0 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 0 q11EdgeS002G001082P05LogP0 q11EdgeS002G001082P05LogP1 q11EdgeS002G001082P05LogP0_exact hBridge19
theorem q11EdgeS002G001082P05LogP2_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P05LogP2 := by
  have hBridge1 : q11EdgeS002G001082P05LogP2 = N3.frac (1151979936540254153792064163568363166047589201) (32261239618202086238486425343947021850197496615761) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP1 = N3.frac (33940829932991534816649) (5679897852796481958796681) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32261239618202086238486425343947021850197496615761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33940829932991534816649 : Int) * (33940829932991534816649 : Int) * (32261239618202086238486425343947021850197496615761 : Int) = (1151979936540254153792064163568363166047589201 : Int) * 5679897852796481958796681 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP1 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (1151979936540254153792064163568363166047589201) (32261239618202086238486425343947021850197496615761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32261239618202086238486425343947021850197496615761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32261239618202086238486425343947021850197496615761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151979936540254153792064163568363166047589201 : Int) * 32261239618202086238486425343947021850197496615761 = (1151979936540254153792064163568363166047589201 : Int) * 32261239618202086238486425343947021850197496615761 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP1 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 1 q11EdgeS002G001082P05LogP1 q11EdgeS002G001082P05LogP2 q11EdgeS002G001082P05LogP1_exact hBridge19
theorem q11EdgeS002G001082P05LogP3_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P05LogP3 := by
  have hBridge1 : q11EdgeS002G001082P05LogP3 = N3.frac (39099155112331146921073790224693719462929302207164805832422007407449) (183240545635978825052212493769426429889665178044593315351228886741379089241) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP2 = N3.frac (1151979936540254153792064163568363166047589201) (32261239618202086238486425343947021850197496615761) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (32261239618202086238486425343947021850197496615761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183240545635978825052212493769426429889665178044593315351228886741379089241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1151979936540254153792064163568363166047589201 : Int) * (33940829932991534816649 : Int) * (183240545635978825052212493769426429889665178044593315351228886741379089241 : Int) = (39099155112331146921073790224693719462929302207164805832422007407449 : Int) * 32261239618202086238486425343947021850197496615761 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP2 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (39099155112331146921073790224693719462929302207164805832422007407449) (183240545635978825052212493769426429889665178044593315351228886741379089241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183240545635978825052212493769426429889665178044593315351228886741379089241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183240545635978825052212493769426429889665178044593315351228886741379089241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39099155112331146921073790224693719462929302207164805832422007407449 : Int) * 183240545635978825052212493769426429889665178044593315351228886741379089241 = (39099155112331146921073790224693719462929302207164805832422007407449 : Int) * 183240545635978825052212493769426429889665178044593315351228886741379089241 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP2 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 2 q11EdgeS002G001082P05LogP2 q11EdgeS002G001082P05LogP3 q11EdgeS002G001082P05LogP2_exact hBridge19
theorem q11EdgeS002G001082P05LogP4_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P05LogP4 := by
  have hBridge1 : q11EdgeS002G001082P05LogP4 = N3.frac (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401) (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP3 = N3.frac (39099155112331146921073790224693719462929302207164805832422007407449) (183240545635978825052212493769426429889665178044593315351228886741379089241) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (183240545635978825052212493769426429889665178044593315351228886741379089241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39099155112331146921073790224693719462929302207164805832422007407449 : Int) * (33940829932991534816649 : Int) * (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 : Int) = (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401 : Int) * 183240545635978825052212493769426429889665178044593315351228886741379089241 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP3 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401) (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401 : Int) * 1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 = (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401 : Int) * 1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP3 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 3 q11EdgeS002G001082P05LogP3 q11EdgeS002G001082P05LogP4 q11EdgeS002G001082P05LogP3_exact hBridge19
theorem q11EdgeS002G001082P05LogP5_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P05LogP5 := by
  have hBridge1 : q11EdgeS002G001082P05LogP5 = N3.frac (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249) (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP4 = N3.frac (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401) (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1327057774191287987310107015600332380544443000392670355070467711835446979897805464051818401 : Int) * (33940829932991534816649 : Int) * (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 : Int) = (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249 : Int) * 1040787581703051891050662562170471467993295106938873794641308218197113256982938447668937048073609121 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP4 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249) (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249 : Int) * 5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 = (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249 : Int) * 5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP4 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 4 q11EdgeS002G001082P05LogP4 q11EdgeS002G001082P05LogP5 q11EdgeS002G001082P05LogP4_exact hBridge19
theorem q11EdgeS002G001082P05LogP6_exact : (q11EdgeS002G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P05LogP6 := by
  have hBridge1 : q11EdgeS002G001082P05LogP6 = N3.frac (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601) (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081) := rfl
  have hBridge2 : q11EdgeS002G001082P05LogP5 = N3.frac (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249) (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401) := rfl
  have hBridge3 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hInt4 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge8 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge10 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge9.trans hBridge8
  have hInt11 : (5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45041442225080788400142305139961635409149489593602025725974976318622383444043872483875039313245268850870579358249 : Int) * (33940829932991534816649 : Int) * (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 : Int) = (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601 : Int) * 5911567150532407469589303746187280827211370373607186958721115584369698891837876159014032320555773085511252849217069906127401 * 5679897852796481958796681 := rfl
  have hBridge15 : (q11EdgeS002G001082P05LogP5 * (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601) (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601 : Int) * 33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 = (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601 : Int) * 33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 := rfl
  have hBridge19 : (q11EdgeS002G001082P05LogP5 * (q11EdgeS002G001082P05LogY ^ 2)) = q11EdgeS002G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05LogY ^ 2) 5 q11EdgeS002G001082P05LogP5 q11EdgeS002G001082P05LogP6 q11EdgeS002G001082P05LogP5_exact hBridge19
def q11EdgeS002G001082P05LogPositive : QI := ⟨((932452187669 : Rat) / 1099511627776), ((932452187671 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P05LogPositive_exact : logPos q11EdgeS002G001082P05LogArgument q11EdgeS002G001082P05LogK = q11EdgeS002G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P05LogArgument q11EdgeS002G001082P05LogK q11EdgeS002G001082P05LogDown q11EdgeS002G001082P05LogUp q11EdgeS002G001082P05LogY q11EdgeS002G001082P05LogH0 q11EdgeS002G001082P05LogP6 q11EdgeS002G001082P05LogPositive
    q11EdgeS002G001082P05LogDown_exact q11EdgeS002G001082P05LogUp_exact q11EdgeS002G001082P05LogY_exact q11EdgeS002G001082P05LogH0_exact q11EdgeS002G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05LogDown = N3.frac (1283741999683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082P05LogUp = N3.frac (320935499921) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G001082P05LogY = N3.frac (184230371907) (2383253627459) := rfl
  have hBridge7 : q11EdgeS002G001082P05LogH0 = N3.frac (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972) (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385) := rfl
  have hBridge8 : q11EdgeS002G001082P05LogP6 = N3.frac (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601) (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1283741999683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283741999682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2383253627459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383253627458 rfl
  have hInt15 : (0 : Int) * 2383253627459 ≤ (184230371907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184230371907 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G001082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184230371907 : Int) * (2280503076477622945284326171842693148032433493555617531608799205428789323862486867295326658390925487067721351011367695722164972 : Int) * (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) = (420137929914530138773048122496472950162495827815994705637338405649831950539937025287721385478411744676411423391868761167620065734768241604 : Int) * 2383253627459 * 2275953352954976875791881942282103118476377593838766979107629499982334073357582321220402443413972637921832346948571913859049385 := rfl
  have hBridge21 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0) = N3.frac (420137929914530138773048122496472950162495827815994705637338405649831950539937025287721385478411744676411423391868761167620065734768241604) (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (420137929914530138773048122496472950162495827815994705637338405649831950539937025287721385478411744676411423391868761167620065734768241604 : Int) * (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) = (840275859829060277546096244992945900324991655631989411274676811299663901079874050575442770956823489352822846783737522335240131469536483208 : Int) * 1 * 5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) = N3.frac (840275859829060277546096244992945900324991655631989411274676811299663901079874050575442770956823489352822846783737522335240131469536483208) (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80022739571262459913015005814374903287331143472449222130204655455029776308414465282197760569097777521865107211439068791629273813293785460447525923795338613628179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184230371907 : Int) * (1528743930498130862207960349469434790998992133509355375717229624219769340263632876294354535925082718385501718667853681137077826300687601 : Int) * (80022739571262459913015005814374903287331143472449222130204655455029776308414465282197760569097777521865107211439068791629273813293785460447525923795338613628179 : Int) = (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 2383253627459 * 33577097564971238426523207543030312579098502300797299730339902627075184139680722181938510519924617822985781458621313199462547615264985015814641956081 := rfl
  have hBridge31 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) = N3.frac (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107) (80022739571262459913015005814374903287331143472449222130204655455029776308414465282197760569097777521865107211439068791629273813293785460447525923795338613628179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2383253627459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (184230371907 : Int) * (184230371907 : Int) * (5679897852796481958796681 : Int) = (33940829932991534816649 : Int) * 2383253627459 * 2383253627459 := rfl
  have hBridge36 : (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) = N3.frac (33940829932991534816649) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G001082P05LogY ^ 2) = (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogY) := pow_two q11EdgeS002G001082P05LogY
  have hBridge38 : (q11EdgeS002G001082P05LogY ^ 2) = N3.frac (33940829932991534816649) (5679897852796481958796681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5679897852796481958796681 - (33940829932991534816649 : Int) * 1) * (5679897852796481958796681 : Int) = (5645957022863490423980032 : Int) * 1 * 5679897852796481958796681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2)) = N3.frac (5645957022863490423980032) (5679897852796481958796681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80022739571262459913015005814374903287331143472449222130204655455029776308414465282197760569097777521865107211439068791629273813293785460447525923795338613628179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5679897852796481958796681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79544555233277744711719834333604573653697012765893846580310690991359076090853683938372791096599179003478811524666034135246497527814951105057052695301728803749888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5645957022863490423980032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 5679897852796481958796681 * (79544555233277744711719834333604573653697012765893846580310690991359076090853683938372791096599179003478811524666034135246497527814951105057052695301728803749888 : Int) = (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 80022739571262459913015005814374903287331143472449222130204655455029776308414465282197760569097777521865107211439068791629273813293785460447525923795338613628179 * (5645957022863490423980032 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))) = N3.frac (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107) (79544555233277744711719834333604573653697012765893846580310690991359076090853683938372791096599179003478811524666034135246497527814951105057052695301728803749888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79544555233277744711719834333604573653697012765893846580310690991359076090853683938372791096599179003478811524666034135246497527814951105057052695301728803749888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * (39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 : Int) = (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 1 * 79544555233277744711719834333604573653697012765893846580310690991359076090853683938372791096599179003478811524666034135246497527814951105057052695301728803749888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2)))) = N3.frac (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107) (39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((320935499921 : Int) * 1099511627776 - (1283741999683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283741999683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1283741999683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1283741999683 : Int) = (1 : Int) * 1099511627776 * (1283741999683 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) / q11EdgeS002G001082P05LogDown) = N3.frac (1) (1283741999683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((840275859829060277546096244992945900324991655631989411274676811299663901079874050575442770956823489352822846783737522335240131469536483208 : Int) * 39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 - (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715) * (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) = (215643699633832904023555691673544088320264946902182567489136194817778183578777102552978545551185651706779213363221919596707976231111106949369852132093168836544103 : Int) * 5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 * 39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) = N3.frac (215643699633832904023555691673544088320264946902182567489136194817778183578777102552978545551185651706779213363221919596707976231111106949369852132093168836544103) (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((215643699633832904023555691673544088320264946902182567489136194817778183578777102552978545551185651706779213363221919596707976231111106949369852132093168836544103 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) * (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Int) = (112583653730254731674907055650277435370747088561228858634302299779561445617681229369154540485777232644391401838427279407303324970382205440604753036483549507877183377253090415543 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogK : Rat) * L2.lo)) = N3.frac (112583653730254731674907055650277435370747088561228858634302299779561445617681229369154540485777232644391401838427279407303324970382205440604753036483549507877183377253090415543) (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((840275859829060277546096244992945900324991655631989411274676811299663901079874050575442770956823489352822846783737522335240131469536483208 : Int) * 39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 + (281641062866239608512927106358663661674829136818595937932214930537725960258525114226621060157990381497899528226966368281342838586578822742053625107 : Int) * 5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715) * (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) = (215643699633852618897956328446139993217710053358499805528713496533433438623914743370196642309181515180990272689926772563683863876890800948070912649685112590301593 : Int) * 5424174084357422395938465522088100725804322945718431571738085272615496056747033474670733475106177273332978124157227443424305522034673062715 * 39772277616638872355859917166802286826848506382946923290155345495679538045426841969186395548299589501739405762333017067623248763907475552528526347650864401874944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) = N3.frac (215643699633852618897956328446139993217710053358499805528713496533433438623914743370196642309181515180990272689926772563683863876890800948070912649685112590301593) (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283741999683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((215643699633852618897956328446139993217710053358499805528713496533433438623914743370196642309181515180990272689926772563683863876890800948070912649685112590301593 : Int) * 1283741999683 + (1 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) * (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) = (215643699634936972075562187325693793253586915415137870650332489258380240852210553694981304135216856895325153807787710755348211544977076786611765161448339678296473 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 * 1283741999683 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) / q11EdgeS002G001082P05LogDown)) = N3.frac (215643699634936972075562187325693793253586915415137870650332489258380240852210553694981304135216856895325153807787710755348211544977076786611765161448339678296473) (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((215643699634936972075562187325693793253586915415137870650332489258380240852210553694981304135216856895325153807787710755348211544977076786611765161448339678296473 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040) * (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Int) = (112583653730360023809516137430590170495886045166548204413734214315465872153153039541650529561974012339660744669920302019989588485430006022976343339531867654210006980136217652297 : Int) * 1392029716582360532455097100838080038939697723403142315155437092348783831589939468921523844190485632560879201681655597366813706736761644338498422167780254065623040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) / q11EdgeS002G001082P05LogDown)) + ((q11EdgeS002G001082P05LogK : Rat) * L2.hi)) = N3.frac (112583653730360023809516137430590170495886045166548204413734214315465872153153039541650529561974012339660744669920302019989588485430006022976343339531867654210006980136217652297) (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932452187669 : Int) * 132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 ≤ (112583653730254731674907055650277435370747088561228858634302299779561445617681229369154540485777232644391401838427279407303324970382205440604753036483549507877183377253090415543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70126446344936913022611658320351817820158195005264381995682048093861583153377285259719654181104439463755596062055056205809581409920945480137285596845899237594534320188180922368 rfl
  have hInt114 : (112583653730254731674907055650277435370747088561228858634302299779561445617681229369154540485777232644391401838427279407303324970382205440604753036483549507877183377253090415543 : Int) * 1099511627776 < ((932452187669 : Int)+1) * 132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62627852492949948058997791146170402690295765737985731983222398732003574125631529449135387722437662640515262862968556519144423520266436677998931727199306266405465679811819077631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogK : Rat) * L2.lo))) = N3.frac (932452187669) 1099511627776 := root129_rdn_cert (932452187669 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932452187671 : Int)-1) * 132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 < (112583653730360023809516137430590170495886045166548204413734214315465872153153039541650529561974012339660744669920302019989588485430006022976343339531867654210006980136217652297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53142073823091265645361636638094832614605292508594079953169217648414632796708764551100350312422720764174906398081428906342265251761587924434488126322538397894769088899655401471 rfl
  have hInt118 : (112583653730360023809516137430590170495886045166548204413734214315465872153153039541650529561974012339660744669920302019989588485430006022976343339531867654210006980136217652297 : Int) * 1099511627776 ≤ (932452187671 : Int) * 132754298837886861081609449466522220510453960743250113978904446825865157279008814708855041903542102104270858925023612724954004930187382158136217324045205504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79612225014795595436247812828427387895848668234656034025735229177450524482300050157754691591119381340095952526942183818611739678425794233701729197722667106105230911100344598528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) / q11EdgeS002G001082P05LogDown)) + ((q11EdgeS002G001082P05LogK : Rat) * L2.hi))) = N3.frac (932452187671) 1099511627776 := root129_rup_cert (932452187671 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G001082P05LogPositive.lo = N3.frac (932452187669) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G001082P05LogPositive.hi = N3.frac (932452187671) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932452187669 : Int) * 1099511627776 = (932452187669 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogK : Rat) * L2.lo))) = q11EdgeS002G001082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932452187671 : Int) * 1099511627776 = (932452187671 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082P05LogY * q11EdgeS002G001082P05LogP6) / ((1 : Rat) - (q11EdgeS002G001082P05LogY ^ 2))))) + ((q11EdgeS002G001082P05LogUp - q11EdgeS002G001082P05LogDown) / q11EdgeS002G001082P05LogDown)) + ((q11EdgeS002G001082P05LogK : Rat) * L2.hi))) = q11EdgeS002G001082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G001082P05LogValue : QI := ⟨((932452187669 : Rat) / 1099511627776), ((932452187671 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P05LogValue_exact : logI q11EdgeS002G001082P05LogArgument = q11EdgeS002G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P05LogArgument q11EdgeS002G001082P05LogK q11EdgeS002G001082P05LogPositive q11EdgeS002G001082P05LogValue q11EdgeS002G001082P05LogK_exact q11EdgeS002G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05LogArgument = N3.frac (14709033257397590756846596050527083880393609) (6299066753227223711232379132219116006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6299066753227223711232379132219116006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6299066753227223711232379132219116006249999 rfl
  have hInt7 : (0 : Int) * 6299066753227223711232379132219116006250000 < (14709033257397590756846596050527083880393609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14709033257397590756846596050527083880393608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P05LogPositive.lo = N3.frac (932452187669) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082P05LogPositive.hi = N3.frac (932452187671) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082P05LogValue.lo = N3.frac (932452187669) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082P05LogValue.hi = N3.frac (932452187671) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932452187669 : Int) * 1099511627776 = (932452187669 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082P05LogPositive.lo = q11EdgeS002G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932452187671 : Int) * 1099511627776 = (932452187671 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082P05LogPositive.hi = q11EdgeS002G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P05AtanMagnitude : Rat := ((6482952498334998577 : Rat) / 608378575000000000)
def q11EdgeS002G001082P05AtanReduced : Rat := ((608378575000000000 : Rat) / 6482952498334998577)
def q11EdgeS002G001082P05AtanRatio : Rat := ((608378575000000000 : Rat) / 6482952498334998577)
def q11EdgeS002G001082P05AtanDown : Rat := ((12897659621 : Rat) / 137438953472)
def q11EdgeS002G001082P05AtanUp : Rat := ((103181276969 : Rat) / 1099511627776)
def q11EdgeS002G001082P05AtanIndex : Nat := 0
theorem q11EdgeS002G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P05AtanArgument = q11EdgeS002G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P05AtanArgument = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (608378575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608378574999999999 rfl
  have hInt5 : (0 : Int) * 608378575000000000 ≤ (6482952498334998577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6482952498334998577 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P05AtanMagnitude = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hInt8 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6482952498334998577 : Int) * 608378575000000000 = (6482952498334998577 : Int) * 608378575000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P05AtanArgument = q11EdgeS002G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P05AtanMagnitude = q11EdgeS002G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P05AtanMagnitude = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (608378575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608378574999999999 rfl
  have hInt5 : (1 : Int) * 608378575000000000 < (6482952498334998577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5874573923334998576 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (608378575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 608378575000000000 * (6482952498334998577 : Int) = (608378575000000000 : Int) * 1 * (6482952498334998577 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P05AtanMagnitude) = N3.frac (608378575000000000) (6482952498334998577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P05AtanReduced = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hInt14 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (608378575000000000 : Int) * 6482952498334998577 = (608378575000000000 : Int) * 6482952498334998577 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P05AtanMagnitude) = q11EdgeS002G001082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P05AtanIndex_exact : atIdx q11EdgeS002G001082P05AtanReduced = q11EdgeS002G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P05AtanReduced = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6482952498334998577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6482952498334998576 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (608378575000000000 : Int) * 8 < (1 : Int) * 6482952498334998577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1615923898334998576 rfl
  have hBridge13 : q11EdgeS002G001082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P05AtanIndex]
theorem q11EdgeS002G001082P05AtanRatio_exact : (q11EdgeS002G001082P05AtanReduced - (q11EdgeS002G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P05AtanReduced * ((q11EdgeS002G001082P05AtanIndex : Rat) / 4)) = q11EdgeS002G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P05AtanReduced = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((608378575000000000 : Int) * 1 - (0 : Int) * 6482952498334998577) * (6482952498334998577 : Int) = (608378575000000000 : Int) * 6482952498334998577 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P05AtanReduced - ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (608378575000000000) (6482952498334998577) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608378575000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6482952498334998577 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P05AtanReduced * ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P05AtanReduced * ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (608378575000000000 : Int) * 1 * (6482952498334998577 : Int) = (608378575000000000 : Int) * 6482952498334998577 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P05AtanReduced - ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P05AtanReduced * ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (608378575000000000) (6482952498334998577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P05AtanRatio = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hInt35 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6482952498334998577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (608378575000000000 : Int) * 6482952498334998577 = (608378575000000000 : Int) * 6482952498334998577 := rfl
  have hBridge38 : ((q11EdgeS002G001082P05AtanReduced - ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P05AtanReduced * ((q11EdgeS002G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P05AtanDown_exact : rdn q11EdgeS002G001082P05AtanRatio = q11EdgeS002G001082P05AtanDown := by
  have hBridge1 : q11EdgeS002G001082P05AtanRatio = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hInt2 : 0 < (6482952498334998577 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103181276968 : Int) * 6482952498334998577 ≤ (608378575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1202252178677125464 rfl
  have hInt4 : (608378575000000000 : Int) * 1099511627776 < ((103181276968 : Int)+1) * 6482952498334998577 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5280700319657873112 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P05AtanRatio) = N3.frac (103181276968) 1099511627776 := root129_rdn_cert (103181276968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103181276968 : Int) * 137438953472 = (12897659621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P05AtanRatio) = q11EdgeS002G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P05AtanUp_exact : rup q11EdgeS002G001082P05AtanRatio = q11EdgeS002G001082P05AtanUp := by
  have hBridge1 : q11EdgeS002G001082P05AtanRatio = N3.frac (608378575000000000) (6482952498334998577) := rfl
  have hInt2 : 0 < (6482952498334998577 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103181276969 : Int)-1) * 6482952498334998577 < (608378575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202252178677125463 rfl
  have hInt4 : (608378575000000000 : Int) * 1099511627776 ≤ (103181276969 : Int) * 6482952498334998577 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5280700319657873113 rfl
  have hBridge5 : (rup q11EdgeS002G001082P05AtanRatio) = N3.frac (103181276969) 1099511627776 := root129_rup_cert (103181276969 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P05AtanUp = N3.frac (103181276969) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103181276969 : Int) * 1099511627776 = (103181276969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P05AtanRatio) = q11EdgeS002G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P05AtanH0 : Rat := ((107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321 : Rat) / (45 * 2 ^ 370))
def q11EdgeS002G001082P05AtanH1 : Rat := ((1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399 : Rat) / (45 * 2 ^ 296))
def q11EdgeS002G001082P05AtanH2 : Rat := ((60280903475880634615650752843272521253758740311193544911080761340001 : Rat) / (45 * 2 ^ 222))
def q11EdgeS002G001082P05AtanH3 : Rat := ((3189470005962278761847953184146355017272705869 : Rat) / (63 * 2 ^ 148))
def q11EdgeS002G001082P05AtanH4 : Rat := ((18753361693906529511805 : Rat) / (9 * 2 ^ 74))
def q11EdgeS002G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P05AtanP1 : Rat := ((166349623699173863641 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G001082P05AtanP2 : Rat := ((27672197304856746745111606284683661776881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G001082P05AtanP3 : Rat := ((4603259608592212995128551554187090606657557631872560060283721 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G001082P05AtanP4 : Rat := ((765750503678920998357310348205524695497369512584476316562018444465576086226088161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G001082P05AtanP5 : Rat := ((127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G001082P05AtanP6 : Rat := ((21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G001082P05AtanH6_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 6 0 = q11EdgeS002G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P05AtanH5_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 5 1 = q11EdgeS002G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-166349623699173863641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH6)) = q11EdgeS002G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 5 0 q11EdgeS002G001082P05AtanH6 q11EdgeS002G001082P05AtanH5 q11EdgeS002G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78b1428b21638f28 : q11EdgeS002G001082P05AtanH4 = N3.frac (18753361693906529511805) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanH4_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 4 2 = q11EdgeS002G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH4 = N3.frac (18753361693906529511805) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_78b1428b21638f28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-166349623699173863641 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-15122693063561260331 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH5) = N3.frac (-15122693063561260331) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-15122693063561260331 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18753361693906529511805 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH5)) = N3.frac (18753361693906529511805) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18753361693906529511805 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18753361693906529511805 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH5)) = q11EdgeS002G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 4 1 q11EdgeS002G001082P05AtanH5 q11EdgeS002G001082P05AtanH4 q11EdgeS002G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8006438ad0cea0c5 : q11EdgeS002G001082P05AtanH3 = N3.frac (3189470005962278761847953184146355017272705869) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanH3_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 3 3 = q11EdgeS002G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH3 = N3.frac (3189470005962278761847953184146355017272705869) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8006438ad0cea0c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH4 = N3.frac (18753361693906529511805) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_78b1428b21638f28
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-166349623699173863641 : Int) * (18753361693906529511805 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-3119614660875852933312892445001291369782005 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH4) = N3.frac (-3119614660875852933312892445001291369782005) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-3119614660875852933312892445001291369782005 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3189470005962278761847953184146355017272705869 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH4)) = N3.frac (3189470005962278761847953184146355017272705869) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3189470005962278761847953184146355017272705869 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3189470005962278761847953184146355017272705869 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH4)) = q11EdgeS002G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 3 2 q11EdgeS002G001082P05AtanH4 q11EdgeS002G001082P05AtanH3 q11EdgeS002G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1e4b814a67353b7 : q11EdgeS002G001082P05AtanH2 = N3.frac (60280903475880634615650752843272521253758740311193544911080761340001) (((45 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanH2_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 2 4 = q11EdgeS002G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH2 = N3.frac (60280903475880634615650752843272521253758740311193544911080761340001) (((45 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1e4b814a67353b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH3 = N3.frac (3189470005962278761847953184146355017272705869) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8006438ad0cea0c5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-166349623699173863641 : Int) * (3189470005962278761847953184146355017272705869 : Int) * (((9 * 2 ^ 222 : Nat) : Int) : Int) = (-75795305041660984470006220504329552384966927904548634280472344147 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH3) = N3.frac (-75795305041660984470006220504329552384966927904548634280472344147) (((9 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 222 : Nat) : Int) + (-75795305041660984470006220504329552384966927904548634280472344147 : Int) * 5) * (((45 * 2 ^ 222 : Nat) : Int) : Int) = (60280903475880634615650752843272521253758740311193544911080761340001 : Int) * 5 * ((9 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH3)) = N3.frac (60280903475880634615650752843272521253758740311193544911080761340001) (((45 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (60280903475880634615650752843272521253758740311193544911080761340001 : Int) * ((45 * 2 ^ 222 : Nat) : Int) = (60280903475880634615650752843272521253758740311193544911080761340001 : Int) * ((45 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH3)) = q11EdgeS002G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 2 3 q11EdgeS002G001082P05AtanH3 q11EdgeS002G001082P05AtanH2 q11EdgeS002G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7dfebde6e8d492f9 : q11EdgeS002G001082P05AtanH1 = N3.frac (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399) (((45 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanH1_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 1 5 = q11EdgeS002G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH1 = N3.frac (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399) (((45 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7dfebde6e8d492f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH2 = N3.frac (60280903475880634615650752843272521253758740311193544911080761340001) (((45 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c1e4b814a67353b7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-166349623699173863641 : Int) * (60280903475880634615650752843272521253758740311193544911080761340001 : Int) * (((45 * 2 ^ 296 : Nat) : Int) : Int) = (-10027705609458965348315902394300105909743468602999736733042218647081530868695323612803641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((45 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH2) = N3.frac (-10027705609458965348315902394300105909743468602999736733042218647081530868695323612803641) (((45 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 296 : Nat) : Int) + (-10027705609458965348315902394300105909743468602999736733042218647081530868695323612803641 : Int) * 3) * (((45 * 2 ^ 296 : Nat) : Int) : Int) = (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399 : Int) * 3 * ((45 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH2)) = N3.frac (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399) (((45 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399 : Int) * ((45 * 2 ^ 296 : Nat) : Int) = (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399 : Int) * ((45 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH2)) = q11EdgeS002G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 1 4 q11EdgeS002G001082P05AtanH2 q11EdgeS002G001082P05AtanH1 q11EdgeS002G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_555401cc890bd66b : q11EdgeS002G001082P05AtanH0 = N3.frac (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321) (((45 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanH0_exact : hsum (-q11EdgeS002G001082P05AtanDown ^ 2) 0 6 = q11EdgeS002G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge8 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (-166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P05AtanH0 = N3.frac (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321) (((45 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_555401cc890bd66b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P05AtanH1 = N3.frac (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399) (((45 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7dfebde6e8d492f9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-166349623699173863641 : Int) * (1899693522204121740528351930489491920076008150458815498238339452622650937659432838434131399 : Int) * (((45 * 2 ^ 370 : Nat) : Int) : Int) = (-316013302562413840236230784028582702308709221284345428103001410841474568906503081582374755632855547724702563759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((45 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH1) = N3.frac (-316013302562413840236230784028582702308709221284345428103001410841474568906503081582374755632855547724702563759) (((45 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 370 : Nat) : Int) + (-316013302562413840236230784028582702308709221284345428103001410841474568906503081582374755632855547724702563759 : Int) * 1) * (((45 * 2 ^ 370 : Nat) : Int) : Int) = (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321 : Int) * 1 * ((45 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH1)) = N3.frac (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321) (((45 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321 : Int) * ((45 * 2 ^ 370 : Nat) : Int) = (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321 : Int) * ((45 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P05AtanDown ^ 2)) * q11EdgeS002G001082P05AtanH1)) = q11EdgeS002G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P05AtanDown ^ 2) 0 5 q11EdgeS002G001082P05AtanH1 q11EdgeS002G001082P05AtanH0 q11EdgeS002G001082P05AtanH1_exact hBridge33
theorem q11EdgeS002G001082P05AtanP0_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52f6e78f445b9e6b : q11EdgeS002G001082P05AtanP1 = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP1_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP1 = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52f6e78f445b9e6b
  have hBridge2 : q11EdgeS002G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP0 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166349623699173863641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (166349623699173863641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP0 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 0 q11EdgeS002G001082P05AtanP0 q11EdgeS002G001082P05AtanP1 q11EdgeS002G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2e8d51895c63271 : q11EdgeS002G001082P05AtanP2 = N3.frac (27672197304856746745111606284683661776881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP2_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP2 = N3.frac (27672197304856746745111606284683661776881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a2e8d51895c63271
  have hBridge2 : q11EdgeS002G001082P05AtanP1 = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52f6e78f445b9e6b
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166349623699173863641 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (27672197304856746745111606284683661776881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP1 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (27672197304856746745111606284683661776881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27672197304856746745111606284683661776881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (27672197304856746745111606284683661776881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP1 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 1 q11EdgeS002G001082P05AtanP1 q11EdgeS002G001082P05AtanP2 q11EdgeS002G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_33e45371582529f3 : q11EdgeS002G001082P05AtanP3 = N3.frac (4603259608592212995128551554187090606657557631872560060283721) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP3_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP3 = N3.frac (4603259608592212995128551554187090606657557631872560060283721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_33e45371582529f3
  have hBridge2 : q11EdgeS002G001082P05AtanP2 = N3.frac (27672197304856746745111606284683661776881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a2e8d51895c63271
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27672197304856746745111606284683661776881 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4603259608592212995128551554187090606657557631872560060283721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP2 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (4603259608592212995128551554187090606657557631872560060283721) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4603259608592212995128551554187090606657557631872560060283721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4603259608592212995128551554187090606657557631872560060283721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP2 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 2 q11EdgeS002G001082P05AtanP2 q11EdgeS002G001082P05AtanP3 q11EdgeS002G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98a9e9680361676b : q11EdgeS002G001082P05AtanP4 = N3.frac (765750503678920998357310348205524695497369512584476316562018444465576086226088161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP4_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP4 = N3.frac (765750503678920998357310348205524695497369512584476316562018444465576086226088161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98a9e9680361676b
  have hBridge2 : q11EdgeS002G001082P05AtanP3 = N3.frac (4603259608592212995128551554187090606657557631872560060283721) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_33e45371582529f3
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4603259608592212995128551554187090606657557631872560060283721 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (765750503678920998357310348205524695497369512584476316562018444465576086226088161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP3 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (765750503678920998357310348205524695497369512584476316562018444465576086226088161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (765750503678920998357310348205524695497369512584476316562018444465576086226088161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (765750503678920998357310348205524695497369512584476316562018444465576086226088161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP3 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 3 q11EdgeS002G001082P05AtanP3 q11EdgeS002G001082P05AtanP4 q11EdgeS002G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91664b8546fe388c : q11EdgeS002G001082P05AtanP5 = N3.frac (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP5_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP5 = N3.frac (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91664b8546fe388c
  have hBridge2 : q11EdgeS002G001082P05AtanP4 = N3.frac (765750503678920998357310348205524695497369512584476316562018444465576086226088161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_98a9e9680361676b
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (765750503678920998357310348205524695497369512584476316562018444465576086226088161 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP4 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP4 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 4 q11EdgeS002G001082P05AtanP4 q11EdgeS002G001082P05AtanP5 q11EdgeS002G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3719b2cc23bd38c : q11EdgeS002G001082P05AtanP6 = N3.frac (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanP6_exact : (q11EdgeS002G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P05AtanP6 = N3.frac (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a3719b2cc23bd38c
  have hBridge2 : q11EdgeS002G001082P05AtanP5 = N3.frac (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91664b8546fe388c
  have hBridge3 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12897659621 : Int) * (12897659621 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (166349623699173863641 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P05AtanDown ^ 2) = (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanDown) := pow_two q11EdgeS002G001082P05AtanDown
  have hBridge10 : (q11EdgeS002G001082P05AtanDown ^ 2) = N3.frac (166349623699173863641) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127382308134441359365755174669473450004944968402657269178449702005221652232026883976662725175858454201 : Int) * (166349623699173863641 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P05AtanP5 * (q11EdgeS002G001082P05AtanDown ^ 2)) = N3.frac (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P05AtanP5 * (q11EdgeS002G001082P05AtanDown ^ 2)) = q11EdgeS002G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P05AtanDown ^ 2) 5 q11EdgeS002G001082P05AtanP5 q11EdgeS002G001082P05AtanP6 q11EdgeS002G001082P05AtanP5_exact hBridge19
def q11EdgeS002G001082P05AtanSeries : QI := ⟨((341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Rat) / (585 * 2 ^ 481)), ((341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Rat) / (585 * 2 ^ 481))⟩
def q11EdgeS002G001082P05AtanShifted : QI := ⟨((341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Rat) / (585 * 2 ^ 481)), ((341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Rat) / (585 * 2 ^ 481))⟩
def q11EdgeS002G001082P05AtanPositive : QI := ⟨((102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Rat) / (11157989501953125 * 2 ^ 481)), ((102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Rat) / (11157989501953125 * 2 ^ 481))⟩
def q11EdgeS002G001082P05AtanValue : QI := ⟨((406057211647 : Rat) / 274877906944), ((812114423295 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_22cc6e0efb89122f : q11EdgeS002G001082P05AtanSeries.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0635f01031906d7 : q11EdgeS002G001082P05AtanSeries.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanSeries_exact : atser q11EdgeS002G001082P05AtanRatio = q11EdgeS002G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P05AtanRatio q11EdgeS002G001082P05AtanDown q11EdgeS002G001082P05AtanUp q11EdgeS002G001082P05AtanH0 q11EdgeS002G001082P05AtanP6 q11EdgeS002G001082P05AtanSeries
    q11EdgeS002G001082P05AtanDown_exact q11EdgeS002G001082P05AtanUp_exact q11EdgeS002G001082P05AtanH0_exact q11EdgeS002G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05AtanDown = N3.frac (12897659621) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G001082P05AtanUp = N3.frac (103181276969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P05AtanH0 = N3.frac (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321) (((45 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_555401cc890bd66b
  have hBridge7 : q11EdgeS002G001082P05AtanP6 = N3.frac (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a3719b2cc23bd38c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (12897659621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12897659621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (12897659621 : Int) * (107904828911655821300911035116024067519162742632411034214088966557362717308374653993224875089937286287986861130321 : Int) * (((45 * 2 ^ 407 : Nat) : Int) : Int) = (1391719754764776662642351948129256665706082949377663041857904733268516499279061579948262879020252880778885116179075580468341 : Int) * 137438953472 * ((45 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) = N3.frac (1391719754764776662642351948129256665706082949377663041857904733268516499279061579948262879020252880778885116179075580468341) (((45 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12897659621 : Int) * (21189999024096533983966640505469244756176510808556173039713174755661789925810708423038473001701974596052232825647017605841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) = N3.frac (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat)) = N3.frac (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((1391719754764776662642351948129256665706082949377663041857904733268516499279061579948262879020252880778885116179075580468341 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261 : Int) * ((45 * 2 ^ 407 : Nat) : Int)) * (((585 * 2 ^ 481 : Nat) : Int) : Int) = (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * ((45 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) - ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat))) = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((1391719754764776662642351948129256665706082949377663041857904733268516499279061579948262879020252880778885116179075580468341 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (273301394782119272371060800658413707749103773804185014324597443467815609058713359717227899363550222023470669322238272173931559446261 : Int) * ((45 * 2 ^ 407 : Nat) : Int)) * (((585 * 2 ^ 481 : Nat) : Int) : Int) = (341754957619346962092367207408753657102162132431628347448946934685508168872811428720963867186597985752463818914653146794213316000025184860970195217 : Int) * ((45 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) + ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat))) = N3.frac (341754957619346962092367207408753657102162132431628347448946934685508168872811428720963867186597985752463818914653146794213316000025184860970195217) (((585 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103181276969 : Int) * 137438953472 - (12897659621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G001082P05AtanUp - q11EdgeS002G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((341754957619346962092367207408753657102162132431628347448946934685508168872811428720963867186597985752463818914653146794213316000025184860970195217 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 481 : Nat) : Int)) * (((585 * 2 ^ 481 : Nat) : Int) : Int) = (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * ((585 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) + ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P05AtanUp - q11EdgeS002G001082P05AtanDown)) = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P05AtanSeries.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22cc6e0efb89122f
  have hBridge52 : q11EdgeS002G001082P05AtanSeries.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0635f01031906d7
  have hInt53 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * ((585 * 2 ^ 481 : Nat) : Int) = (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) - ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat))) = q11EdgeS002G001082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * ((585 * 2 ^ 481 : Nat) : Int) = (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanH0) + ((q11EdgeS002G001082P05AtanDown * q11EdgeS002G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P05AtanUp - q11EdgeS002G001082P05AtanDown)) = q11EdgeS002G001082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7336ce85df67a8f : q11EdgeS002G001082P05AtanShifted.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b353e43e1adfb321 : q11EdgeS002G001082P05AtanShifted.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanShifted_exact : atanS q11EdgeS002G001082P05AtanReduced = q11EdgeS002G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P05AtanReduced q11EdgeS002G001082P05AtanRatio q11EdgeS002G001082P05AtanIndex q11EdgeS002G001082P05AtanSeries q11EdgeS002G001082P05AtanShifted
    q11EdgeS002G001082P05AtanIndex_exact q11EdgeS002G001082P05AtanRatio_exact q11EdgeS002G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05AtanSeries.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_22cc6e0efb89122f
  have hBridge5 : q11EdgeS002G001082P05AtanSeries.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d0635f01031906d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 481 : Nat) : Int) + (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * 1) * (((585 * 2 ^ 481 : Nat) : Int) : Int) = (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * 1 * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P05AtanSeries.lo) = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 481 : Nat) : Int) + (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * 1) * (((585 * 2 ^ 481 : Nat) : Int) : Int) = (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * 1 * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P05AtanSeries.hi) = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P05AtanShifted.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7336ce85df67a8f
  have hBridge17 : q11EdgeS002G001082P05AtanShifted.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b353e43e1adfb321
  have hInt18 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * ((585 * 2 ^ 481 : Nat) : Int) = (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P05AtanSeries.lo) = q11EdgeS002G001082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * ((585 * 2 ^ 481 : Nat) : Int) = (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P05AtanSeries.hi) = q11EdgeS002G001082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32f733f6a4592007 : q11EdgeS002G001082P05AtanPositive.lo = N3.frac (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde2fc50eef8b311 : q11EdgeS002G001082P05AtanPositive.hi = N3.frac (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P05AtanPositive_exact : atanP q11EdgeS002G001082P05AtanMagnitude = q11EdgeS002G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P05AtanMagnitude q11EdgeS002G001082P05AtanReduced q11EdgeS002G001082P05AtanShifted q11EdgeS002G001082P05AtanPositive
    q11EdgeS002G001082P05AtanReduced_exact q11EdgeS002G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05AtanMagnitude = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (608378575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608378574999999999 rfl
  have hInt7 : (1 : Int) * 608378575000000000 < (6482952498334998577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5874573923334998576 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P05AtanShifted.lo = N3.frac (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b7336ce85df67a8f
  have hBridge24 : q11EdgeS002G001082P05AtanShifted.hi = N3.frac (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137) (((585 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b353e43e1adfb321
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 481 : Nat) : Int) - (341754957622668842199499473275717363567900278155041473980213193007888417048754194217419631133049718288929066460380069256241954391362042219975973137 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) = (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Int) * 100000000000000000000 * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P05AtanShifted.hi) = N3.frac (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 481 : Nat) : Int) - (341754957619322364966836816674240261630102875197930928109304558034218955102899325316148582984223435241521099394671034433974314555529531020620031727 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) = (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Int) * 200000000000000000000 * ((585 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P05AtanShifted.lo) = N3.frac (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P05AtanPositive.lo = N3.frac (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32f733f6a4592007
  have hBridge46 : q11EdgeS002G001082P05AtanPositive.hi = N3.frac (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fde2fc50eef8b311
  have hInt47 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) = (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P05AtanShifted.hi) = q11EdgeS002G001082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) = (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P05AtanShifted.lo) = q11EdgeS002G001082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P05AtanValue_exact : atanI q11EdgeS002G001082P05AtanArgument = q11EdgeS002G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P05AtanArgument q11EdgeS002G001082P05AtanMagnitude q11EdgeS002G001082P05AtanPositive q11EdgeS002G001082P05AtanValue
    q11EdgeS002G001082P05AtanMagnitude_exact q11EdgeS002G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05AtanArgument = N3.frac (6482952498334998577) (608378575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (608378575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608378574999999999 rfl
  have hInt7 : (0 : Int) * 608378575000000000 ≤ (6482952498334998577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6482952498334998577 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P05AtanPositive.lo = N3.frac (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32f733f6a4592007
  have hBridge10 : q11EdgeS002G001082P05AtanPositive.hi = N3.frac (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749) (((11157989501953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fde2fc50eef8b311
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1624228846588 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) ≤ (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47068458421137779561127381660574262114186969866346221750032938202555353606887398726537673627042785504065106431363182665256880040664506242744088018103479128031232 rfl
  have hInt13 : (102910871408716325005586176589168197180084299614275438068399253875969913457994381581918549769989739921108148925660134655867019582248977006512060281651541379704307 : Int) * 1099511627776 < ((1624228846588 : Int)+1) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22596416683188676713219327759782575687285881446634739982930884024191871857344583991753764296088882706097962519519647931431850800872345522094311981896520871968767 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P05AtanPositive.lo) = N3.frac (1624228846588) 1099511627776 := root129_rdn_cert (1624228846588 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1624228846590 : Int)-1) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) < (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47584297914127580581638343862317610904646174305390235927116290932087518470286881861666530079630847573891161823016348281450902774723185892417479005342916855988223 rfl
  have hInt17 : (102910871408780153993679073730068344741946858870855801699829649652876108968446288494056143474612426534670003436322794546109646294721754181333805430648349173684749 : Int) * 1099511627776 ≤ (1624228846590 : Int) * ((11157989501953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22080577190198875692708365558039226896826677007590725805847531294659706993945100856624907843500820636271907127866482315237828066813665872420920994657083144011776 rfl
  have hBridge18 : (rup q11EdgeS002G001082P05AtanPositive.hi) = N3.frac (1624228846590) 1099511627776 := root129_rup_cert (1624228846590 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P05AtanValue.lo = N3.frac (406057211647) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082P05AtanValue.hi = N3.frac (812114423295) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624228846588 : Int) * 274877906944 = (406057211647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P05AtanPositive.lo) = q11EdgeS002G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624228846590 : Int) * 549755813888 = (812114423295 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P05AtanPositive.hi) = q11EdgeS002G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P05 : EV := ⟨⟨((-365798293971 : Rat) / 549755813888), ((-731596587939 : Rat) / 1099511627776)⟩, ⟨((932452187669 : Rat) / 2199023255552), ((932452187671 : Rat) / 2199023255552)⟩, ⟨((406057211647 : Rat) / 274877906944), ((812114423295 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082P05AtU_exact : edge q11EdgeS002G001082P05U q11EdgeS002G001082Y = q11EdgeS002G001082P05 := by
  refine q11Edge082_exact q11EdgeS002G001082P05U q11EdgeS002G001082Y q11EdgeS002G001082P05LogArgument q11EdgeS002G001082P05AtanArgument q11EdgeS002G001082P05LogValue q11EdgeS002G001082P05AtanValue q11EdgeS002G001082P05
    q11EdgeS002G001082P05LogArgument_exact q11EdgeS002G001082P05AtanArgument_exact q11EdgeS002G001082P05LogValue_exact q11EdgeS002G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P05U = N3.frac (3818459021519314161853) (2509794165509837922500) := rfl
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
  have hInt18 : (0 : Int) * 2509794165509837922500 ≤ (3818459021519314161853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3818459021519314161853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P05LogValue.lo = N3.frac (932452187669) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082P05LogValue.hi = N3.frac (932452187671) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932452187669 : Int) * (2199023255552 : Int) = (932452187669 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) = N3.frac (932452187669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932452187671 : Int) * (2199023255552 : Int) = (932452187671 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) = N3.frac (932452187671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P05AtanValue.lo = N3.frac (406057211647) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082P05AtanValue.hi = N3.frac (812114423295) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932452187669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266571067883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266571067883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3818459021519314161853 : Int) * (-1266571067883 : Int) * (5519095736604858902219818270720000 : Int) = (-4836349720553193015087919312067199 : Int) * 2509794165509837922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4836349720553193015087919312067199) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (406057211647 : Int) * (2155896772111273008679616512 : Int) = (454701572151475406005390625 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.lo) = N3.frac (454701572151475406005390625) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4836349720553193015087919312067199 : Int) * 2155896772111273008679616512 + (454701572151475406005390625 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-3672313695845415975714119312067199 : Int) * 5519095736604858902219818270720000 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.lo)) = N3.frac (-3672313695845415975714119312067199) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932452187671 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266571067881 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266571067881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2509794165509837922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3818459021519314161853 : Int) * (-1266571067881 : Int) * (5519095736604858902219818270720000 : Int) = (-4836349720545556097044880683743493 : Int) * 2509794165509837922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4836349720545556097044880683743493) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (812114423295 : Int) * (4311793544222546017359233024 : Int) = (909403144304070608825390625 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.hi) = N3.frac (909403144304070608825390625) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5519095736604858902219818270720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4836349720545556097044880683743493 : Int) * 4311793544222546017359233024 + (909403144304070608825390625 : Int) * 5519095736604858902219818270720000) * (5519095736604858902219818270720000 : Int) = (-3672313695836345717748380683743493 : Int) * 5519095736604858902219818270720000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.hi)) = N3.frac (-3672313695836345717748380683743493) (5519095736604858902219818270720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-731596587942 : Int) * 5519095736604858902219818270720000 ≤ (-3672313695845415975714119312067199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2262036437096247672779551671320576 rfl
  have hInt80 : (-3672313695845415975714119312067199 : Int) * 1099511627776 < ((-731596587942 : Int)+1) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3257059299508611229440266599399423 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.lo))) = N3.frac (-731596587942) 1099511627776 := root129_rdn_cert (-731596587942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5519095736604858902219818270720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-731596587939 : Int)-1) * 5519095736604858902219818270720000 < (-3672313695836345717748380683743493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196699064144039534699357438738431 rfl
  have hInt84 : (-3672313695836345717748380683743493 : Int) * 1099511627776 ≤ (-731596587939 : Int) * 5519095736604858902219818270720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4322396672460819367520460831981568 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.hi))) = N3.frac (-731596587939) 1099511627776 := root129_rup_cert (-731596587939 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P05.g.lo = N3.frac (-365798293971) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-731596587942 : Int) * 549755813888 = (-365798293971 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.lo))) = q11EdgeS002G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P05.g.hi = N3.frac (-731596587939) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-731596587939 : Int) * 1099511627776 = (-731596587939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P05AtanValue.hi))) = q11EdgeS002G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P05.l.lo = N3.frac (932452187669) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932452187669 : Int) * 2199023255552 = (932452187669 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.lo) = q11EdgeS002G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P05.l.hi = N3.frac (932452187671) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932452187671 : Int) * 2199023255552 = (932452187671 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P05LogValue.hi) = q11EdgeS002G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P05.a.lo = N3.frac (406057211647) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406057211647 : Int) * 274877906944 = (406057211647 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082P05AtanValue.lo = q11EdgeS002G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P05.a.hi = N3.frac (812114423295) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812114423295 : Int) * 549755813888 = (812114423295 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082P05AtanValue.hi = q11EdgeS002G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P05_exact : edge (q11EdgeS002G001082X - pinnedEdge 5) q11EdgeS002G001082Y = q11EdgeS002G001082P05 := by
  rw [q11EdgeS002G001082P05U_exact]
  exact q11EdgeS002G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
