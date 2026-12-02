/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082P03U : Rat := ((85884679590769421271 : Rat) / 54109030455663801250)
def q11EdgeS004G005082P03LogArgument : Rat := ((8453586519036452573515973126872267255441 : Rat) / 2927787176851952791130074769599501562500)
def q11EdgeS004G005082P03AtanArgument : Rat := ((85884679590769421271 : Rat) / 32823898772500000000)
theorem q11EdgeS004G005082P03U_exact : q11EdgeS004G005082X - pinnedEdge 3 = q11EdgeS004G005082P03U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (20 : Int) * 216436121822655205000) * (54109030455663801250 : Int) = (85884679590769421271 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 3) = N3.frac (85884679590769421271) (54109030455663801250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P03U = N3.frac (85884679590769421271) (54109030455663801250) := rfl
  have hInt9 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (85884679590769421271 : Int) * 54109030455663801250 = (85884679590769421271 : Int) * 54109030455663801250 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 3) = q11EdgeS004G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P03LogArgument_exact : q11EdgeS004G005082P03U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P03LogArgument := by
  have hBridge1 : q11EdgeS004G005082P03U = N3.frac (85884679590769421271) (54109030455663801250) := rfl
  have hInt2 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85884679590769421271 : Int) * (85884679590769421271 : Int) * (2927787176851952791130074769599501562500 : Int) = (7376178188409125566759723126872267255441 : Int) * 54109030455663801250 * 54109030455663801250 := rfl
  have hBridge6 : (q11EdgeS004G005082P03U * q11EdgeS004G005082P03U) = N3.frac (7376178188409125566759723126872267255441) (2927787176851952791130074769599501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03U ^ 2) = (q11EdgeS004G005082P03U * q11EdgeS004G005082P03U) := pow_two q11EdgeS004G005082P03U
  have hBridge8 : (q11EdgeS004G005082P03U ^ 2) = N3.frac (7376178188409125566759723126872267255441) (2927787176851952791130074769599501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7376178188409125566759723126872267255441 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 2927787176851952791130074769599501562500) * (2927787176851952791130074769599501562500 : Int) = (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P03U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P03LogArgument = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := rfl
  have hInt23 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 = (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 := rfl
  have hBridge26 : ((q11EdgeS004G005082P03U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P03AtanArgument_exact : q11EdgeS004G005082P03U / q11EdgeS004G005082Y = q11EdgeS004G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P03U = N3.frac (85884679590769421271) (54109030455663801250) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85884679590769421271 : Int) * 43287224364531041 * (32823898772500000000 : Int) = (85884679590769421271 : Int) * 54109030455663801250 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P03U / q11EdgeS004G005082Y) = N3.frac (85884679590769421271) (32823898772500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P03AtanArgument = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hInt10 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85884679590769421271 : Int) * 32823898772500000000 = (85884679590769421271 : Int) * 32823898772500000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P03U / q11EdgeS004G005082Y) = q11EdgeS004G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P03LogK : Int := 2
def q11EdgeS004G005082P03LogDown : Rat := ((793672500137 : Rat) / 1099511627776)
def q11EdgeS004G005082P03LogUp : Rat := ((396836250069 : Rat) / 549755813888)
def q11EdgeS004G005082P03LogY : Rat := ((-305839127639 : Rat) / 1893184127913)
theorem q11EdgeS004G005082P03LogK_exact : logRed q11EdgeS004G005082P03LogArgument = q11EdgeS004G005082P03LogK := by
  have hBridge1 : q11EdgeS004G005082P03LogArgument = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := rfl
  have hInt2 : (2927787176851952791130074769599501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-168927772786449752379634740533140723339 : Int) * 8453586519036452573515973126872267255441 + (487755925023847950254652435337163024975 : Int) * 2927787176851952791130074769599501562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P03LogArgument.num = (8453586519036452573515973126872267255441 : Int) ∧ q11EdgeS004G005082P03LogArgument.den = (2927787176851952791130074769599501562500 : Nat) := N3.canonical hInt2 (-168927772786449752379634740533140723339) (487755925023847950254652435337163024975) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8453586519036452573515973126872267255441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8453586519036452573515973126872267255441 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8453586519036452573515973126872267255441 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2927787176851952791130074769599501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2927787176851952791130074769599501562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2927787176851952791130074769599501562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5855574353703905582260149539199003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8453586519036452573515973126872267255441 : Int) * 1 * (5855574353703905582260149539199003125000 : Int) = (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P03LogArgument / pow2z (1 : Int)) = N3.frac (8453586519036452573515973126872267255441) (5855574353703905582260149539199003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (5855574353703905582260149539199003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5855574353703905582260149539199003124999 rfl
  have hInt41 : (4 : Int) * 5855574353703905582260149539199003125000 < (8453586519036452573515973126872267255441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938462142293735391507321223820789266322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8453586519036452573515973126872267255441 : Int) - (Nat.log2 2927787176851952791130074769599501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G005082P03LogDown_exact : rdn (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK) = q11EdgeS004G005082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogArgument = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := rfl
  have hInt10 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8453586519036452573515973126872267255441 : Int) * 1 * (11711148707407811164520299078398006250000 : Int) = (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK) = N3.frac (8453586519036452573515973126872267255441) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11711148707407811164520299078398006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793672500137 : Int) * 11711148707407811164520299078398006250000 ≤ (8453586519036452573515973126872267255441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6466200799564720424876548467986046479216 rfl
  have hInt18 : (8453586519036452573515973126872267255441 : Int) * 1099511627776 < ((793672500137 : Int)+1) * 11711148707407811164520299078398006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5244947907843090739643750610411959770783 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK)) = N3.frac (793672500137) 1099511627776 := root129_rdn_cert (793672500137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P03LogDown = N3.frac (793672500137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793672500137 : Int) * 1099511627776 = (793672500137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK)) = q11EdgeS004G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P03LogUp_exact : rup (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK) = q11EdgeS004G005082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogArgument = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := rfl
  have hInt10 : (2927787176851952791130074769599501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8453586519036452573515973126872267255441 : Int) * 1 * (11711148707407811164520299078398006250000 : Int) = (8453586519036452573515973126872267255441 : Int) * 2927787176851952791130074769599501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK) = N3.frac (8453586519036452573515973126872267255441) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11711148707407811164520299078398006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793672500138 : Int)-1) * 11711148707407811164520299078398006250000 < (8453586519036452573515973126872267255441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6466200799564720424876548467986046479215 rfl
  have hInt18 : (8453586519036452573515973126872267255441 : Int) * 1099511627776 ≤ (793672500138 : Int) * 11711148707407811164520299078398006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5244947907843090739643750610411959770784 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK)) = N3.frac (793672500138) 1099511627776 := root129_rup_cert (793672500138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P03LogUp = N3.frac (396836250069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793672500138 : Int) * 549755813888 = (396836250069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P03LogArgument / pow2z q11EdgeS004G005082P03LogK)) = q11EdgeS004G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P03LogY_exact : logCoordinate q11EdgeS004G005082P03LogDown = q11EdgeS004G005082P03LogY := by
  have hBridge1 : q11EdgeS004G005082P03LogDown = N3.frac (793672500137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793672500137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305839127639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P03LogDown - (1 : Rat)) = N3.frac (-305839127639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793672500137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893184127913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P03LogDown + (1 : Rat)) = N3.frac (1893184127913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305839127639 : Int) * 1099511627776 * (1893184127913 : Int) = (-305839127639 : Int) * 1099511627776 * (1893184127913 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P03LogDown - (1 : Rat)) / (q11EdgeS004G005082P03LogDown + (1 : Rat))) = N3.frac (-305839127639) (1893184127913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P03LogDown = ((q11EdgeS004G005082P03LogDown - (1 : Rat)) / (q11EdgeS004G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P03LogDown = N3.frac (-305839127639) (1893184127913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt23 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305839127639 : Int) * 1893184127913 = (-305839127639 : Int) * 1893184127913 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P03LogDown = q11EdgeS004G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P03LogH0 : Rat := ((25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572 : Rat) / 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985)
def q11EdgeS004G005082P03LogH1 : Rat := ((2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547 : Rat) / 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065)
def q11EdgeS004G005082P03LogH2 : Rat := ((401412866469190413035711945407916189661292061956936649509306796131991923552 : Rat) / 1969587814517541276415227359669692011037964750598891389847872541067564625385)
def q11EdgeS004G005082P03LogH3 : Rat := ((16026294901227614634841612687418396276371756075295 : Rat) / 109905552752859182636609024751224788928599858337733)
def q11EdgeS004G005082P03LogH4 : Rat := ((497128959406834945759508 : Rat) / 4380623062666529978121251)
def q11EdgeS004G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P03LogP1 : Rat := ((93537571994984533714321 : Rat) / 3584146142181706345735569)
def q11EdgeS004G005082P03LogP2 : Rat := ((8749277374716914922404610839286782704440491041 : Rat) / 12846103568516008360123132763130170134511671753761)
def q11EdgeS004G005082P03LogP3 : Rat := ((818386162341672703475348941961801363839656007602774323938704853898161 : Rat) / 46042312547163302565550769446823969089199175988026032489950267193787225009)
def q11EdgeS004G005082P03LogP4 : Rat := ((76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681 : Rat) / 165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121)
def q11EdgeS004G005082P03LogP5 : Rat := ((7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601 : Rat) / 591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849)
def q11EdgeS004G005082P03LogP6 : Rat := ((669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921 : Rat) / 2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081)
theorem q11EdgeS004G005082P03LogH6_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 6 0 = q11EdgeS004G005082P03LogH6 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P03LogH5_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 5 1 = q11EdgeS004G005082P03LogH5 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3584146142181706345735569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH6)) = q11EdgeS004G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 5 0 q11EdgeS004G005082P03LogH6 q11EdgeS004G005082P03LogH5 q11EdgeS004G005082P03LogH6_exact hBridge32
theorem q11EdgeS004G005082P03LogH4_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 4 2 = q11EdgeS004G005082P03LogH4 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH4 = N3.frac (497128959406834945759508) (4380623062666529978121251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39425607563998769803091259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (1 : Int) * (39425607563998769803091259 : Int) = (93537571994984533714321 : Int) * 3584146142181706345735569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH5) = N3.frac (93537571994984533714321) (39425607563998769803091259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39425607563998769803091259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4380623062666529978121251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39425607563998769803091259 + (93537571994984533714321 : Int) * 9) * (4380623062666529978121251 : Int) = (497128959406834945759508 : Int) * 9 * 39425607563998769803091259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH5)) = N3.frac (497128959406834945759508) (4380623062666529978121251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4380623062666529978121251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4380623062666529978121251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497128959406834945759508 : Int) * 4380623062666529978121251 = (497128959406834945759508 : Int) * 4380623062666529978121251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH5)) = q11EdgeS004G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 4 1 q11EdgeS004G005082P03LogH5 q11EdgeS004G005082P03LogH4 q11EdgeS004G005082P03LogH5_exact hBridge32
theorem q11EdgeS004G005082P03LogH3_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 3 3 = q11EdgeS004G005082P03LogH3 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH3 = N3.frac (16026294901227614634841612687418396276371756075295) (109905552752859182636609024751224788928599858337733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH4 = N3.frac (497128959406834945759508) (4380623062666529978121251) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4380623062666529978121251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15700793250408454662372717821603541275514265476819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (497128959406834945759508 : Int) * (15700793250408454662372717821603541275514265476819 : Int) = (46500235831308567495556409402122142979641514068 : Int) * 3584146142181706345735569 * 4380623062666529978121251 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH4) = N3.frac (46500235831308567495556409402122142979641514068) (15700793250408454662372717821603541275514265476819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15700793250408454662372717821603541275514265476819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109905552752859182636609024751224788928599858337733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15700793250408454662372717821603541275514265476819 + (46500235831308567495556409402122142979641514068 : Int) * 7) * (109905552752859182636609024751224788928599858337733 : Int) = (16026294901227614634841612687418396276371756075295 : Int) * 7 * 15700793250408454662372717821603541275514265476819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH4)) = N3.frac (16026294901227614634841612687418396276371756075295) (109905552752859182636609024751224788928599858337733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109905552752859182636609024751224788928599858337733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109905552752859182636609024751224788928599858337733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16026294901227614634841612687418396276371756075295 : Int) * 109905552752859182636609024751224788928599858337733 = (16026294901227614634841612687418396276371756075295 : Int) * 109905552752859182636609024751224788928599858337733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH4)) = q11EdgeS004G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 3 2 q11EdgeS004G005082P03LogH4 q11EdgeS004G005082P03LogH3 q11EdgeS004G005082P03LogH4_exact hBridge32
theorem q11EdgeS004G005082P03LogH2_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 2 4 = q11EdgeS004G005082P03LogH2 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH2 = N3.frac (401412866469190413035711945407916189661292061956936649509306796131991923552) (1969587814517541276415227359669692011037964750598891389847872541067564625385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH3 = N3.frac (16026294901227614634841612687418396276371756075295) (109905552752859182636609024751224788928599858337733) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109905552752859182636609024751224788928599858337733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393917562903508255283045471933938402207592950119778277969574508213512925077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (16026294901227614634841612687418396276371756075295 : Int) * (393917562903508255283045471933938402207592950119778277969574508213512925077 : Int) = (1499060713136431550533294694795557490739822367431674307946457583695799695 : Int) * 3584146142181706345735569 * 109905552752859182636609024751224788928599858337733 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH3) = N3.frac (1499060713136431550533294694795557490739822367431674307946457583695799695) (393917562903508255283045471933938402207592950119778277969574508213512925077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (393917562903508255283045471933938402207592950119778277969574508213512925077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1969587814517541276415227359669692011037964750598891389847872541067564625385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 393917562903508255283045471933938402207592950119778277969574508213512925077 + (1499060713136431550533294694795557490739822367431674307946457583695799695 : Int) * 5) * (1969587814517541276415227359669692011037964750598891389847872541067564625385 : Int) = (401412866469190413035711945407916189661292061956936649509306796131991923552 : Int) * 5 * 393917562903508255283045471933938402207592950119778277969574508213512925077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH3)) = N3.frac (401412866469190413035711945407916189661292061956936649509306796131991923552) (1969587814517541276415227359669692011037964750598891389847872541067564625385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1969587814517541276415227359669692011037964750598891389847872541067564625385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1969587814517541276415227359669692011037964750598891389847872541067564625385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401412866469190413035711945407916189661292061956936649509306796131991923552 : Int) * 1969587814517541276415227359669692011037964750598891389847872541067564625385 = (401412866469190413035711945407916189661292061956936649509306796131991923552 : Int) * 1969587814517541276415227359669692011037964750598891389847872541067564625385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH3)) = q11EdgeS004G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 2 3 q11EdgeS004G005082P03LogH3 q11EdgeS004G005082P03LogH2 q11EdgeS004G005082P03LogH3_exact hBridge32
theorem q11EdgeS004G005082P03LogH1_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 1 5 = q11EdgeS004G005082P03LogH1 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH1 = N3.frac (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547) (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH2 = N3.frac (401412866469190413035711945407916189661292061956936649509306796131991923552) (1969587814517541276415227359669692011037964750598891389847872541067564625385) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1969587814517541276415227359669692011037964750598891389847872541067564625385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (401412866469190413035711945407916189661292061956936649509306796131991923552 : Int) * (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) = (37547184897075011342623653820694611906792349226041571753852384915721966037925502526959024039588192 : Int) * 3584146142181706345735569 * 1969587814517541276415227359669692011037964750598891389847872541067564625385 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH2) = N3.frac (37547184897075011342623653820694611906792349226041571753852384915721966037925502526959024039588192) (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 + (37547184897075011342623653820694611906792349226041571753852384915721966037925502526959024039588192 : Int) * 3) * (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) = (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547 : Int) * 3 * 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH2)) = N3.frac (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547) (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547 : Int) * 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 = (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547 : Int) * 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH2)) = q11EdgeS004G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 1 4 q11EdgeS004G005082P03LogH2 q11EdgeS004G005082P03LogH1 q11EdgeS004G005082P03LogH2_exact hBridge32
theorem q11EdgeS004G005082P03LogH0_exact : hsum (q11EdgeS004G005082P03LogY ^ 2) 0 6 = q11EdgeS004G005082P03LogH0 := by
  have hBridge1 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt2 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge6 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge8 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P03LogH0 = N3.frac (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572) (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P03LogH1 = N3.frac (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547) (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065) := rfl
  have hInt19 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93537571994984533714321 : Int) * (2390644040594122931866183931845318612143790780131805797866391099618905725908452948513802361291194547 : Int) * (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) = (223615039061453501929625031652740975433823832225501808740454450085686661266860205506693547615373466753769636878828931007587 : Int) * 3584146142181706345735569 * 7059290567091143761570680834073872000710995292717292678337616144109551279611582337960530011754819065 := rfl
  have hBridge23 : ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH1) = N3.frac (223615039061453501929625031652740975433823832225501808740454450085686661266860205506693547615373466753769636878828931007587) (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 + (223615039061453501929625031652740975433823832225501808740454450085686661266860205506693547615373466753769636878828931007587 : Int) * 1) * (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) = (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572 : Int) * 1 * 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH1)) = N3.frac (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572) (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572 : Int) * 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 = (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572 : Int) * 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P03LogY ^ 2) * q11EdgeS004G005082P03LogH1)) = q11EdgeS004G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 0 5 q11EdgeS004G005082P03LogH1 q11EdgeS004G005082P03LogH0 q11EdgeS004G005082P03LogH1_exact hBridge32
theorem q11EdgeS004G005082P03LogP0_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P03LogP0 := by
  have hBridge1 : q11EdgeS004G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P03LogP1_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P03LogP1 := by
  have hBridge1 : q11EdgeS004G005082P03LogP1 = N3.frac (93537571994984533714321) (3584146142181706345735569) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93537571994984533714321 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP0 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93537571994984533714321 : Int) * 3584146142181706345735569 = (93537571994984533714321 : Int) * 3584146142181706345735569 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP0 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 0 q11EdgeS004G005082P03LogP0 q11EdgeS004G005082P03LogP1 q11EdgeS004G005082P03LogP0_exact hBridge19
theorem q11EdgeS004G005082P03LogP2_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P03LogP2 := by
  have hBridge1 : q11EdgeS004G005082P03LogP2 = N3.frac (8749277374716914922404610839286782704440491041) (12846103568516008360123132763130170134511671753761) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP1 = N3.frac (93537571994984533714321) (3584146142181706345735569) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12846103568516008360123132763130170134511671753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93537571994984533714321 : Int) * (93537571994984533714321 : Int) * (12846103568516008360123132763130170134511671753761 : Int) = (8749277374716914922404610839286782704440491041 : Int) * 3584146142181706345735569 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP1 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (8749277374716914922404610839286782704440491041) (12846103568516008360123132763130170134511671753761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12846103568516008360123132763130170134511671753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12846103568516008360123132763130170134511671753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8749277374716914922404610839286782704440491041 : Int) * 12846103568516008360123132763130170134511671753761 = (8749277374716914922404610839286782704440491041 : Int) * 12846103568516008360123132763130170134511671753761 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP1 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 1 q11EdgeS004G005082P03LogP1 q11EdgeS004G005082P03LogP2 q11EdgeS004G005082P03LogP1_exact hBridge19
theorem q11EdgeS004G005082P03LogP3_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P03LogP3 := by
  have hBridge1 : q11EdgeS004G005082P03LogP3 = N3.frac (818386162341672703475348941961801363839656007602774323938704853898161) (46042312547163302565550769446823969089199175988026032489950267193787225009) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP2 = N3.frac (8749277374716914922404610839286782704440491041) (12846103568516008360123132763130170134511671753761) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (12846103568516008360123132763130170134511671753761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46042312547163302565550769446823969089199175988026032489950267193787225009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8749277374716914922404610839286782704440491041 : Int) * (93537571994984533714321 : Int) * (46042312547163302565550769446823969089199175988026032489950267193787225009 : Int) = (818386162341672703475348941961801363839656007602774323938704853898161 : Int) * 12846103568516008360123132763130170134511671753761 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP2 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (818386162341672703475348941961801363839656007602774323938704853898161) (46042312547163302565550769446823969089199175988026032489950267193787225009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46042312547163302565550769446823969089199175988026032489950267193787225009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46042312547163302565550769446823969089199175988026032489950267193787225009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818386162341672703475348941961801363839656007602774323938704853898161 : Int) * 46042312547163302565550769446823969089199175988026032489950267193787225009 = (818386162341672703475348941961801363839656007602774323938704853898161 : Int) * 46042312547163302565550769446823969089199175988026032489950267193787225009 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP2 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 2 q11EdgeS004G005082P03LogP2 q11EdgeS004G005082P03LogP3 q11EdgeS004G005082P03LogP2_exact hBridge19
theorem q11EdgeS004G005082P03LogP4_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P03LogP4 := by
  have hBridge1 : q11EdgeS004G005082P03LogP4 = N3.frac (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681) (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP3 = N3.frac (818386162341672703475348941961801363839656007602774323938704853898161) (46042312547163302565550769446823969089199175988026032489950267193787225009) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (46042312547163302565550769446823969089199175988026032489950267193787225009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (818386162341672703475348941961801363839656007602774323938704853898161 : Int) * (93537571994984533714321 : Int) * (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 : Int) = (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681 : Int) * 46042312547163302565550769446823969089199175988026032489950267193787225009 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP3 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681) (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681 : Int) * 165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 = (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681 : Int) * 165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP3 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 3 q11EdgeS004G005082P03LogP3 q11EdgeS004G005082P03LogP4 q11EdgeS004G005082P03LogP3_exact hBridge19
theorem q11EdgeS004G005082P03LogP5_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P03LogP5 := by
  have hBridge1 : q11EdgeS004G005082P03LogP5 = N3.frac (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601) (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP4 = N3.frac (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681) (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76549854579733310895869221584860405607170421836580174746991384134908188837845542085201263681 : Int) * (93537571994984533714321 : Int) * (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 : Int) = (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601 : Int) * 165022376893039724296457474043285319497140149699884763909191026745418081861049976731544857417645121 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP4 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601) (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601 : Int) * 591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 = (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601 : Int) * 591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP4 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 4 q11EdgeS004G005082P03LogP4 q11EdgeS004G005082P03LogP5 q11EdgeS004G005082P03LogP4_exact hBridge19
theorem q11EdgeS004G005082P03LogP6_exact : (q11EdgeS004G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P03LogP6 := by
  have hBridge1 : q11EdgeS004G005082P03LogP6 = N3.frac (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921) (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081) := rfl
  have hBridge2 : q11EdgeS004G005082P03LogP5 = N3.frac (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601) (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849) := rfl
  have hBridge3 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hInt4 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge8 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge10 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge9.trans hBridge8
  have hInt11 : (591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7160287533957401093902469200228540154703550216599181908791424014328650795842250655159313027465749873492697846875601 : Int) * (93537571994984533714321 : Int) * (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 : Int) = (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921 : Int) * 591464315514843887559723768849859539898270922502672348141618646996330583559949353675538892604067575736625334669832549008849 * 3584146142181706345735569 := rfl
  have hBridge15 : (q11EdgeS004G005082P03LogP5 * (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921) (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921 : Int) * 2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 = (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921 : Int) * 2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 := rfl
  have hBridge19 : (q11EdgeS004G005082P03LogP5 * (q11EdgeS004G005082P03LogY ^ 2)) = q11EdgeS004G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03LogY ^ 2) 5 q11EdgeS004G005082P03LogP5 q11EdgeS004G005082P03LogP6 q11EdgeS004G005082P03LogP5_exact hBridge19
def q11EdgeS004G005082P03LogPositive : QI := ⟨((1165860429227 : Rat) / 1099511627776), ((291465107365 : Rat) / 274877906944)⟩
theorem q11EdgeS004G005082P03LogPositive_exact : logPos q11EdgeS004G005082P03LogArgument q11EdgeS004G005082P03LogK = q11EdgeS004G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P03LogArgument q11EdgeS004G005082P03LogK q11EdgeS004G005082P03LogDown q11EdgeS004G005082P03LogUp q11EdgeS004G005082P03LogY q11EdgeS004G005082P03LogH0 q11EdgeS004G005082P03LogP6 q11EdgeS004G005082P03LogPositive
    q11EdgeS004G005082P03LogDown_exact q11EdgeS004G005082P03LogUp_exact q11EdgeS004G005082P03LogY_exact q11EdgeS004G005082P03LogH0_exact q11EdgeS004G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03LogDown = N3.frac (793672500137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P03LogUp = N3.frac (396836250069) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082P03LogY = N3.frac (-305839127639) (1893184127913) := rfl
  have hBridge7 : q11EdgeS004G005082P03LogH0 = N3.frac (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572) (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985) := rfl
  have hBridge8 : q11EdgeS004G005082P03LogP6 = N3.frac (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921) (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793672500137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793672500136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893184127913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893184127912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305839127639 : Int) * 1 < (0 : Int) * 1893184127913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305839127638 rfl
  have hBridge16 : q11EdgeS004G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082P03LogY) = N3.frac (305839127639) (1893184127913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305839127639) (1893184127913))
  have hInt18 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305839127639 : Int) * (25525144091640886469762252921341176848859857739284263368131918793817606069109138112738079509011597539931631175532776860830572 : Int) * (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) = (-7806587801847223789976725785194264813344921842748341808750189956972365746655690746282981070732328430746448546427240556167667049461379508 : Int) * 1893184127913 * 25301529052579432967832627889688435873426033907058761559391464343731919407842277907231385961396224073177861538653947929822985 := rfl
  have hBridge22 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0) = N3.frac (-7806587801847223789976725785194264813344921842748341808750189956972365746655690746282981070732328430746448546427240556167667049461379508) (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7806587801847223789976725785194264813344921842748341808750189956972365746655690746282981070732328430746448546427240556167667049461379508 : Int) * (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) = (-15613175603694447579953451570388529626689843685496683617500379913944731493311381492565962141464656861492897092854481112335334098922759016 : Int) * 1 * 47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) = N3.frac (-15613175603694447579953451570388529626689843685496683617500379913944731493311381492565962141464656861492897092854481112335334098922759016) (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4013350704857734716750565862557158555865536795256879585787544738837198975596385331690914482243376173053195100791214245125196843223098717551642077964389145010953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305839127639 : Int) * (669755910712330669031450000745912462480717533013122053888473901903599028721877739417197033547267972337945195297976618171973788757359181921 : Int) * (4013350704857734716750565862557158555865536795256879585787544738837198975596385331690914482243376173053195100791214245125196843223098717551642077964389145010953 : Int) = (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 1893184127913 * 2119894544690671282734657631861930425944034083046152894333033432574907412402731846994415618157924009297913620370333429130362882250743382688795050081 := rfl
  have hBridge32 : ((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) = N3.frac (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519) (4013350704857734716750565862557158555865536795256879585787544738837198975596385331690914482243376173053195100791214245125196843223098717551642077964389145010953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893184127913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305839127639 : Int) * (-305839127639 : Int) * (3584146142181706345735569 : Int) = (93537571994984533714321 : Int) * 1893184127913 * 1893184127913 := rfl
  have hBridge37 : (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) = N3.frac (93537571994984533714321) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082P03LogY ^ 2) = (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogY) := pow_two q11EdgeS004G005082P03LogY
  have hBridge39 : (q11EdgeS004G005082P03LogY ^ 2) = N3.frac (93537571994984533714321) (3584146142181706345735569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3584146142181706345735569 - (93537571994984533714321 : Int) * 1) * (3584146142181706345735569 : Int) = (3490608570186721812021248 : Int) * 1 * 3584146142181706345735569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2)) = N3.frac (3490608570186721812021248) (3584146142181706345735569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4013350704857734716750565862557158555865536795256879585787544738837198975596385331690914482243376173053195100791214245125196843223098717551642077964389145010953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3584146142181706345735569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3908611928701625459138716707766733784256687016866501492887632928633546116527749286528970458245651885435579616609979690517240272683275649404401735808988244606976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3490608570186721812021248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 3584146142181706345735569 * (3908611928701625459138716707766733784256687016866501492887632928633546116527749286528970458245651885435579616609979690517240272683275649404401735808988244606976 : Int) = (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 4013350704857734716750565862557158555865536795256879585787544738837198975596385331690914482243376173053195100791214245125196843223098717551642077964389145010953 * (3490608570186721812021248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))) = N3.frac (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519) (3908611928701625459138716707766733784256687016866501492887632928633546116527749286528970458245651885435579616609979690517240272683275649404401735808988244606976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3908611928701625459138716707766733784256687016866501492887632928633546116527749286528970458245651885435579616609979690517240272683275649404401735808988244606976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * (1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 : Int) = (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 1 * 3908611928701625459138716707766733784256687016866501492887632928633546116527749286528970458245651885435579616609979690517240272683275649404401735808988244606976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2)))) = N3.frac (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519) (1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G005082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396836250069 : Int) * 1099511627776 - (793672500137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793672500137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793672500137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793672500137 : Int) = (1 : Int) * 1099511627776 * (793672500137 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) / q11EdgeS004G005082P03LogDown) = N3.frac (1) (793672500137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15613175603694447579953451570388529626689843685496683617500379913944731493311381492565962141464656861492897092854481112335334098922759016 : Int) * 1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 - (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305) * (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) = (-22295243694931803149269103968187047657513906680474061919468794446536100696961520907868675520444016369436953716082221600165387768497077947263609294765819179333061 : Int) * 47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 * 1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) = N3.frac (-22295243694931803149269103968187047657513906680474061919468794446536100696961520907868675520444016369436953716082221600165387768497077947263609294765819179333061) (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22295243694931803149269103968187047657513906680474061919468794446536100696961520907868675520444016369436953716082221600165387768497077947263609294765819179333061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) * (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Int) = (6916835131164145955909866278425347200326077884810509102347702977045046035938655615298140101122676687197585871272106745741796719535743376828469273956545876973184508870573999947 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogK : Rat) * L2.lo)) = N3.frac (6916835131164145955909866278425347200326077884810509102347702977045046035938655615298140101122676687197585871272106745741796719535743376828469273956545876973184508870573999947) (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15613175603694447579953451570388529626689843685496683617500379913944731493311381492565962141464656861492897092854481112335334098922759016 : Int) * 1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 + (204837563463323186897083901283375766820160968155505432101082805955215188418746792977368905014675054331601541827724653563535858432324398040105340214519 : Int) * 47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305) * (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) = (-22295243680593173706836480885391174567677603003062794148583414199460304280096457718556400012028193018409699912870113672224662019049567857000901431958445364316731 : Int) * 47900453214273026926366255013086843034313090453845409597662337378564148711997482272853238147628221555830366491594838751416439581687480305 * 1954305964350812729569358353883366892128343508433250746443816464316773058263874643264485229122825942717789808304989845258620136341637824702200867904494122303488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) = N3.frac (-22295243680593173706836480885391174567677603003062794148583414199460304280096457718556400012028193018409699912870113672224662019049567857000901431958445364316731) (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793672500137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22295243680593173706836480885391174567677603003062794148583414199460304280096457718556400012028193018409699912870113672224662019049567857000901431958445364316731 : Int) * 793672500137 + (1 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) * (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) = (-22295243680506991170915844302778320612717645527662074268953887974706027820398343972571004235666711725234270537617614916275473512431267639511634518882148197304891 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 * 793672500137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) / q11EdgeS004G005082P03LogDown)) = N3.frac (-22295243680506991170915844302778320612717645527662074268953887974706027820398343972571004235666711725234270537617614916275473512431267639511634518882148197304891) (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22295243680506991170915844302778320612717645527662074268953887974706027820398343972571004235666711725234270537617614916275473512431267639511634518882148197304891 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080) * (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Int) = (6916835132539803226197385836656060466304520671750494695472463654136682734548412474867674917755498329999938504224148800860372725723865134042069259596841442555204702042391263413 : Int) * 68400708752278445534927542385917841224492022795163776125533576251087057039235612514256983019298907995122643290674644584051704771957323864577030376657294280622080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) / q11EdgeS004G005082P03LogDown)) + ((q11EdgeS004G005082P03LogK : Rat) * L2.hi)) = N3.frac (6916835132539803226197385836656060466304520671750494695472463654136682734548412474867674917755498329999938504224148800860372725723865134042069259596841442555204702042391263413) (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1165860429227 : Int) * 6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 ≤ (6916835131164145955909866278425347200326077884810509102347702977045046035938655615298140101122676687197585871272106745741796719535743376828469273956545876973184508870573999947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2888199466275627602123947634293078941446928286043553133927363547201335746905982448555587310411555853333775438463192875385929546261627115902799211232409234671929989189307727872 rfl
  have hInt115 : (6916835131164145955909866278425347200326077884810509102347702977045046035938655615298140101122676687197585871272106745741796719535743376828469273956545876973184508870573999947 : Int) * 1099511627776 < ((1165860429227 : Int)+1) * 6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3635000449827587189643892025008472994177387242364857522575701204527395126129030036400866300895484170004794516473277593521589295668507072232064678143019373328070010810692272127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogK : Rat) * L2.lo))) = N3.frac (1165860429227) 1099511627776 := root129_rdn_cert (1165860429227 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1165860429460 : Int)-1) * 6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 < (6916835132539803226197385836656060466304520671750494695472463654136682734548412474867674917755498329999938504224148800860372725723865134042069259596841442555204702042391263413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056983446049224919673108309807899870675239213886727144677721150568254063664154833717753272675448138244762059835861347920360368477285804905979806974555611518689790708823359487 rfl
  have hInt119 : (6916835132539803226197385836656060466304520671750494695472463654136682734548412474867674917755498329999938504224148800860372725723865134042069259596841442555204702042391263413 : Int) * 1099511627776 ≤ (1165860429460 : Int) * 6523199916103214791767839659301551935624315528408410656503064751728730873035012484956453611307040023338569954936470468907518841930134188134863889375428608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4466216470053989872094731349493652064949076314521683511825343601160476809370857651238700338631591885093807895100609120987158473452848383228884082400872996481310209291176640512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) / q11EdgeS004G005082P03LogDown)) + ((q11EdgeS004G005082P03LogK : Rat) * L2.hi))) = N3.frac (1165860429460) 1099511627776 := root129_rup_cert (1165860429460 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082P03LogPositive.lo = N3.frac (1165860429227) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082P03LogPositive.hi = N3.frac (291465107365) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1165860429227 : Int) * 1099511627776 = (1165860429227 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogK : Rat) * L2.lo))) = q11EdgeS004G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1165860429460 : Int) * 274877906944 = (291465107365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082P03LogY * q11EdgeS004G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082P03LogY) * q11EdgeS004G005082P03LogP6) / ((1 : Rat) - (q11EdgeS004G005082P03LogY ^ 2))))) + ((q11EdgeS004G005082P03LogUp - q11EdgeS004G005082P03LogDown) / q11EdgeS004G005082P03LogDown)) + ((q11EdgeS004G005082P03LogK : Rat) * L2.hi))) = q11EdgeS004G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082P03LogValue : QI := ⟨((1165860429227 : Rat) / 1099511627776), ((291465107365 : Rat) / 274877906944)⟩
theorem q11EdgeS004G005082P03LogValue_exact : logI q11EdgeS004G005082P03LogArgument = q11EdgeS004G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P03LogArgument q11EdgeS004G005082P03LogK q11EdgeS004G005082P03LogPositive q11EdgeS004G005082P03LogValue q11EdgeS004G005082P03LogK_exact q11EdgeS004G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03LogArgument = N3.frac (8453586519036452573515973126872267255441) (2927787176851952791130074769599501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2927787176851952791130074769599501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2927787176851952791130074769599501562499 rfl
  have hInt7 : (0 : Int) * 2927787176851952791130074769599501562500 < (8453586519036452573515973126872267255441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8453586519036452573515973126872267255440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P03LogPositive.lo = N3.frac (1165860429227) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082P03LogPositive.hi = N3.frac (291465107365) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G005082P03LogValue.lo = N3.frac (1165860429227) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082P03LogValue.hi = N3.frac (291465107365) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1165860429227 : Int) * 1099511627776 = (1165860429227 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082P03LogPositive.lo = q11EdgeS004G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291465107365 : Int) * 274877906944 = (291465107365 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G005082P03LogPositive.hi = q11EdgeS004G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P03AtanMagnitude : Rat := ((85884679590769421271 : Rat) / 32823898772500000000)
def q11EdgeS004G005082P03AtanReduced : Rat := ((32823898772500000000 : Rat) / 85884679590769421271)
def q11EdgeS004G005082P03AtanRatio : Rat := ((-20236882045769421271 : Rat) / 204593257954038842542)
def q11EdgeS004G005082P03AtanDown : Rat := ((-27188930053 : Rat) / 274877906944)
def q11EdgeS004G005082P03AtanUp : Rat := ((-108755720211 : Rat) / 1099511627776)
def q11EdgeS004G005082P03AtanIndex : Nat := 2
theorem q11EdgeS004G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P03AtanArgument = q11EdgeS004G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P03AtanArgument = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32823898772500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32823898772499999999 rfl
  have hInt5 : (0 : Int) * 32823898772500000000 ≤ (85884679590769421271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85884679590769421271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P03AtanMagnitude = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hInt8 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85884679590769421271 : Int) * 32823898772500000000 = (85884679590769421271 : Int) * 32823898772500000000 := rfl
  have hBridge11 : q11EdgeS004G005082P03AtanArgument = q11EdgeS004G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P03AtanMagnitude = q11EdgeS004G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P03AtanMagnitude = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32823898772500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32823898772499999999 rfl
  have hInt5 : (1 : Int) * 32823898772500000000 < (85884679590769421271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53060780818269421270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32823898772500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32823898772500000000 * (85884679590769421271 : Int) = (32823898772500000000 : Int) * 1 * (85884679590769421271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P03AtanMagnitude) = N3.frac (32823898772500000000) (85884679590769421271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P03AtanReduced = N3.frac (32823898772500000000) (85884679590769421271) := rfl
  have hInt14 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32823898772500000000 : Int) * 85884679590769421271 = (32823898772500000000 : Int) * 85884679590769421271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P03AtanMagnitude) = q11EdgeS004G005082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P03AtanIndex_exact : atIdx q11EdgeS004G005082P03AtanReduced = q11EdgeS004G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P03AtanReduced = N3.frac (32823898772500000000) (85884679590769421271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (85884679590769421271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85884679590769421270 rfl
  have hInt12 : (1 : Int) * 85884679590769421271 ≤ (32823898772500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176706510589230578729 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (85884679590769421271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85884679590769421270 rfl
  have hInt24 : (3 : Int) * 85884679590769421271 ≤ (32823898772500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4937151407691736187 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (85884679590769421271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85884679590769421270 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (32823898772500000000 : Int) * 8 < (5 : Int) * 85884679590769421271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166832207773847106354 rfl
  have hBridge37 : q11EdgeS004G005082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G005082P03AtanIndex]
theorem q11EdgeS004G005082P03AtanRatio_exact : (q11EdgeS004G005082P03AtanReduced - (q11EdgeS004G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P03AtanReduced * ((q11EdgeS004G005082P03AtanIndex : Rat) / 4)) = q11EdgeS004G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P03AtanReduced = N3.frac (32823898772500000000) (85884679590769421271) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G005082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G005082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171769359181538842542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32823898772500000000 : Int) * 2 - (1 : Int) * 85884679590769421271) * (171769359181538842542 : Int) = (-20236882045769421271 : Int) * 85884679590769421271 * 2 := rfl
  have hBridge16 : (q11EdgeS004G005082P03AtanReduced - ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20236882045769421271) (171769359181538842542) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32823898772500000000 : Int) * (1 : Int) * (85884679590769421271 : Int) = (16411949386250000000 : Int) * 85884679590769421271 * 2 := rfl
  have hBridge22 : (q11EdgeS004G005082P03AtanReduced * ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (16411949386250000000) (85884679590769421271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 85884679590769421271 + (16411949386250000000 : Int) * 1) * (85884679590769421271 : Int) = (102296628977019421271 : Int) * 1 * 85884679590769421271 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P03AtanReduced * ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (102296628977019421271) (85884679590769421271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (171769359181538842542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85884679590769421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204593257954038842542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102296628977019421271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20236882045769421271 : Int) * 85884679590769421271 * (204593257954038842542 : Int) = (-20236882045769421271 : Int) * 171769359181538842542 * (102296628977019421271 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P03AtanReduced - ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P03AtanReduced * ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20236882045769421271) (204593257954038842542) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P03AtanRatio = N3.frac (-20236882045769421271) (204593257954038842542) := rfl
  have hInt35 : (204593257954038842542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (204593257954038842542 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20236882045769421271 : Int) * 204593257954038842542 = (-20236882045769421271 : Int) * 204593257954038842542 := rfl
  have hBridge38 : ((q11EdgeS004G005082P03AtanReduced - ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P03AtanReduced * ((q11EdgeS004G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P03AtanDown_exact : rdn q11EdgeS004G005082P03AtanRatio = q11EdgeS004G005082P03AtanDown := by
  have hBridge1 : q11EdgeS004G005082P03AtanRatio = N3.frac (-20236882045769421271) (204593257954038842542) := rfl
  have hInt2 : 0 < (204593257954038842542 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108755720212 : Int) * 204593257954038842542 ≤ (-20236882045769421271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56146598835386035608 rfl
  have hInt4 : (-20236882045769421271 : Int) * 1099511627776 < ((-108755720212 : Int)+1) * 204593257954038842542 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148446659118652806933 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P03AtanRatio) = N3.frac (-108755720212) 1099511627776 := root129_rdn_cert (-108755720212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108755720212 : Int) * 274877906944 = (-27188930053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P03AtanRatio) = q11EdgeS004G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P03AtanUp_exact : rup q11EdgeS004G005082P03AtanRatio = q11EdgeS004G005082P03AtanUp := by
  have hBridge1 : q11EdgeS004G005082P03AtanRatio = N3.frac (-20236882045769421271) (204593257954038842542) := rfl
  have hInt2 : 0 < (204593257954038842542 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108755720211 : Int)-1) * 204593257954038842542 < (-20236882045769421271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56146598835386035607 rfl
  have hInt4 : (-20236882045769421271 : Int) * 1099511627776 ≤ (-108755720211 : Int) * 204593257954038842542 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148446659118652806934 rfl
  have hBridge5 : (rup q11EdgeS004G005082P03AtanRatio) = N3.frac (-108755720211) 1099511627776 := root129_rup_cert (-108755720211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P03AtanUp = N3.frac (-108755720211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108755720211 : Int) * 1099511627776 = (-108755720211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P03AtanRatio) = q11EdgeS004G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P03AtanH0 : Rat := ((8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G005082P03AtanH1 : Rat := ((37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G005082P03AtanH2 : Rat := ((296858608451217627425931474127583913612313873636668673606813550855055853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G005082P03AtanH3 : Rat := ((560923660778969623326555679257899792152449540559 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G005082P03AtanH4 : Rat := ((824483359728215218365215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P03AtanP1 : Rat := ((739237917426926582809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G005082P03AtanP2 : Rat := ((546472698561699524757572644814969934330481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G005082P03AtanP3 : Rat := ((403973339615423374457037039281389008068522970199864388619301129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G005082P03AtanP4 : Rat := ((298632410273306113834683394398947626154817223962909465308761715786156513625725691361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G005082P03AtanP5 : Rat := ((220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G005082P03AtanP6 : Rat := ((163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G005082P03AtanH6_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 6 0 = q11EdgeS004G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P03AtanH5_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 5 1 = q11EdgeS004G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-739237917426926582809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH6)) = q11EdgeS004G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 5 0 q11EdgeS004G005082P03AtanH6 q11EdgeS004G005082P03AtanH5 q11EdgeS004G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c1dc849a6e7e7ced : q11EdgeS004G005082P03AtanH4 = N3.frac (824483359728215218365215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanH4_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 4 2 = q11EdgeS004G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH4 = N3.frac (824483359728215218365215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1dc849a6e7e7ced
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-739237917426926582809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-739237917426926582809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH5) = N3.frac (-739237917426926582809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-739237917426926582809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824483359728215218365215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH5)) = N3.frac (824483359728215218365215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824483359728215218365215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824483359728215218365215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH5)) = q11EdgeS004G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 4 1 q11EdgeS004G005082P03AtanH5 q11EdgeS004G005082P03AtanH4 q11EdgeS004G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4369443afc3d01a7 : q11EdgeS004G005082P03AtanH3 = N3.frac (560923660778969623326555679257899792152449540559) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanH3_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 3 3 = q11EdgeS004G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH3 = N3.frac (560923660778969623326555679257899792152449540559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4369443afc3d01a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH4 = N3.frac (824483359728215218365215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1dc849a6e7e7ced
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-739237917426926582809 : Int) * (824483359728215218365215 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-609489361798641367503652092014325979302588935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH4) = N3.frac (-609489361798641367503652092014325979302588935) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-609489361798641367503652092014325979302588935 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560923660778969623326555679257899792152449540559 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH4)) = N3.frac (560923660778969623326555679257899792152449540559) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560923660778969623326555679257899792152449540559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560923660778969623326555679257899792152449540559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH4)) = q11EdgeS004G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 3 2 q11EdgeS004G005082P03AtanH4 q11EdgeS004G005082P03AtanH3 q11EdgeS004G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_022d890f24601f43 : q11EdgeS004G005082P03AtanH2 = N3.frac (296858608451217627425931474127583913612313873636668673606813550855055853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanH2_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 2 4 = q11EdgeS004G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH2 = N3.frac (296858608451217627425931474127583913612313873636668673606813550855055853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_022d890f24601f43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH3 = N3.frac (560923660778969623326555679257899792152449540559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4369443afc3d01a7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-739237917426926582809 : Int) * (560923660778969623326555679257899792152449540559 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-414656038829733323467277831457950259394956744092238812732655917650231 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH3) = N3.frac (-414656038829733323467277831457950259394956744092238812732655917650231) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-414656038829733323467277831457950259394956744092238812732655917650231 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296858608451217627425931474127583913612313873636668673606813550855055853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH3)) = N3.frac (296858608451217627425931474127583913612313873636668673606813550855055853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296858608451217627425931474127583913612313873636668673606813550855055853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296858608451217627425931474127583913612313873636668673606813550855055853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH3)) = q11EdgeS004G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 2 3 q11EdgeS004G005082P03AtanH3 q11EdgeS004G005082P03AtanH2 q11EdgeS004G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9fc0a4374d2c2e72 : q11EdgeS004G005082P03AtanH1 = N3.frac (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanH1_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 1 5 = q11EdgeS004G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH1 = N3.frac (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9fc0a4374d2c2e72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH2 = N3.frac (296858608451217627425931474127583913612313873636668673606813550855055853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_022d890f24601f43
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-739237917426926582809 : Int) * (296858608451217627425931474127583913612313873636668673606813550855055853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-219449139481733546295540924370951967544564248223275986391498516802960535816122536382124631077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH2) = N3.frac (-219449139481733546295540924370951967544564248223275986391498516802960535816122536382124631077) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-219449139481733546295540924370951967544564248223275986391498516802960535816122536382124631077 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH2)) = N3.frac (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH2)) = q11EdgeS004G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 1 4 q11EdgeS004G005082P03AtanH2 q11EdgeS004G005082P03AtanH1 q11EdgeS004G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b61535a266581174 : q11EdgeS004G005082P03AtanH0 = N3.frac (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanH0_exact : hsum (-q11EdgeS004G005082P03AtanDown ^ 2) 0 6 = q11EdgeS004G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge8 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (-739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P03AtanH0 = N3.frac (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b61535a266581174
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P03AtanH1 = N3.frac (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9fc0a4374d2c2e72
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-739237917426926582809 : Int) * (37424975703179569327945335397434356448686571666723225925364376987266005883810339793887058877403 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-27665961098571792095615705038349751515740616329311506546546385972777948059810414011760515002253103523368050458365027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH1) = N3.frac (-27665961098571792095615705038349751515740616329311506546546385972777948059810414011760515002253103523368050458365027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-27665961098571792095615705038349751515740616329311506546546385972777948059810414011760515002253103523368050458365027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH1)) = N3.frac (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P03AtanDown ^ 2)) * q11EdgeS004G005082P03AtanH1)) = q11EdgeS004G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P03AtanDown ^ 2) 0 5 q11EdgeS004G005082P03AtanH1 q11EdgeS004G005082P03AtanH0 q11EdgeS004G005082P03AtanH1_exact hBridge33
theorem q11EdgeS004G005082P03AtanP0_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a4931ab6932da87 : q11EdgeS004G005082P03AtanP1 = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP1_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP1 = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1a4931ab6932da87
  have hBridge2 : q11EdgeS004G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP0 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (739237917426926582809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (739237917426926582809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP0 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 0 q11EdgeS004G005082P03AtanP0 q11EdgeS004G005082P03AtanP1 q11EdgeS004G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_945417a150e81424 : q11EdgeS004G005082P03AtanP2 = N3.frac (546472698561699524757572644814969934330481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP2_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP2 = N3.frac (546472698561699524757572644814969934330481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_945417a150e81424
  have hBridge2 : q11EdgeS004G005082P03AtanP1 = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1a4931ab6932da87
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (739237917426926582809 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (546472698561699524757572644814969934330481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP1 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (546472698561699524757572644814969934330481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (546472698561699524757572644814969934330481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (546472698561699524757572644814969934330481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP1 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 1 q11EdgeS004G005082P03AtanP1 q11EdgeS004G005082P03AtanP2 q11EdgeS004G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49442318a6ad1b43 : q11EdgeS004G005082P03AtanP3 = N3.frac (403973339615423374457037039281389008068522970199864388619301129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP3_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP3 = N3.frac (403973339615423374457037039281389008068522970199864388619301129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_49442318a6ad1b43
  have hBridge2 : q11EdgeS004G005082P03AtanP2 = N3.frac (546472698561699524757572644814969934330481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_945417a150e81424
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (546472698561699524757572644814969934330481 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (403973339615423374457037039281389008068522970199864388619301129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP2 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (403973339615423374457037039281389008068522970199864388619301129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403973339615423374457037039281389008068522970199864388619301129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (403973339615423374457037039281389008068522970199864388619301129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP2 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 2 q11EdgeS004G005082P03AtanP2 q11EdgeS004G005082P03AtanP3 q11EdgeS004G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c073aa2a5e13cc00 : q11EdgeS004G005082P03AtanP4 = N3.frac (298632410273306113834683394398947626154817223962909465308761715786156513625725691361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP4_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP4 = N3.frac (298632410273306113834683394398947626154817223962909465308761715786156513625725691361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c073aa2a5e13cc00
  have hBridge2 : q11EdgeS004G005082P03AtanP3 = N3.frac (403973339615423374457037039281389008068522970199864388619301129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_49442318a6ad1b43
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403973339615423374457037039281389008068522970199864388619301129 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (298632410273306113834683394398947626154817223962909465308761715786156513625725691361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP3 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (298632410273306113834683394398947626154817223962909465308761715786156513625725691361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298632410273306113834683394398947626154817223962909465308761715786156513625725691361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (298632410273306113834683394398947626154817223962909465308761715786156513625725691361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP3 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 3 q11EdgeS004G005082P03AtanP3 q11EdgeS004G005082P03AtanP4 q11EdgeS004G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26d9b37bcb980d0d : q11EdgeS004G005082P03AtanP5 = N3.frac (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP5_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP5 = N3.frac (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26d9b37bcb980d0d
  have hBridge2 : q11EdgeS004G005082P03AtanP4 = N3.frac (298632410273306113834683394398947626154817223962909465308761715786156513625725691361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c073aa2a5e13cc00
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298632410273306113834683394398947626154817223962909465308761715786156513625725691361 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP4 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP4 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 4 q11EdgeS004G005082P03AtanP4 q11EdgeS004G005082P03AtanP5 q11EdgeS004G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_079c11e587ac07dd : q11EdgeS004G005082P03AtanP6 = N3.frac (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanP6_exact : (q11EdgeS004G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P03AtanP6 = N3.frac (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_079c11e587ac07dd
  have hBridge2 : q11EdgeS004G005082P03AtanP5 = N3.frac (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26d9b37bcb980d0d
  have hBridge3 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27188930053 : Int) * (-27188930053 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (739237917426926582809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P03AtanDown ^ 2) = (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanDown) := pow_two q11EdgeS004G005082P03AtanDown
  have hBridge10 : (q11EdgeS004G005082P03AtanDown ^ 2) = N3.frac (739237917426926582809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220760401046622326728514119760216450865941324658102228214893339612815329976491049045358651242550742413049 : Int) * (739237917426926582809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P03AtanP5 * (q11EdgeS004G005082P03AtanDown ^ 2)) = N3.frac (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P03AtanP5 * (q11EdgeS004G005082P03AtanDown ^ 2)) = q11EdgeS004G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P03AtanDown ^ 2) 5 q11EdgeS004G005082P03AtanP5 q11EdgeS004G005082P03AtanP6 q11EdgeS004G005082P03AtanP5_exact hBridge19
def q11EdgeS004G005082P03AtanSeries : QI := ⟨((-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797 : Rat) / (45045 * 2 ^ 494)), ((-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G005082P03AtanShifted : QI := ⟨((80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G005082P03AtanPositive : QI := ⟨((52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Rat) / (859165191650390625 * 2 ^ 494)), ((264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G005082P03AtanValue : QI := ⟨((1325725997759 : Rat) / 1099511627776), ((1325725997761 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_82473238323da82a : q11EdgeS004G005082P03AtanSeries.lo = N3.frac (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6068af63fb9447ff : q11EdgeS004G005082P03AtanSeries.hi = N3.frac (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanSeries_exact : atser q11EdgeS004G005082P03AtanRatio = q11EdgeS004G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P03AtanRatio q11EdgeS004G005082P03AtanDown q11EdgeS004G005082P03AtanUp q11EdgeS004G005082P03AtanH0 q11EdgeS004G005082P03AtanP6 q11EdgeS004G005082P03AtanSeries
    q11EdgeS004G005082P03AtanDown_exact q11EdgeS004G005082P03AtanUp_exact q11EdgeS004G005082P03AtanH0_exact q11EdgeS004G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03AtanDown = N3.frac (-27188930053) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G005082P03AtanUp = N3.frac (-108755720211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P03AtanH0 = N3.frac (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b61535a266581174
  have hBridge7 : q11EdgeS004G005082P03AtanP6 = N3.frac (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_079c11e587ac07dd
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27188930053 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27188930052 rfl
  have hBridge11 : q11EdgeS004G005082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-27188930053 : Int) * (8505331005808107612313563916649001613146840419430861787481005904384186173080054259022641520821261439938817323692454813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-231250849794528774611490330832914427012133609381858883209331620600381643899203346818011344452902820405722564813418813594520195089 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) = N3.frac (-231250849794528774611490330832914427012133609381858883209331620600381643899203346818011344452902820405722564813418813594520195089) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082P03AtanDown) = N3.frac (27188930053) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27188930053) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27188930053 : Int) * (163194459120038192334859059438440186018607102918858607058018815299324268638802066036268833735983263205033286654121992380674641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) = N3.frac (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat)) = N3.frac (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-231250849794528774611490330832914427012133609381858883209331620600381643899203346818011344452902820405722564813418813594520195089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) - (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat))) = N3.frac (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-231250849794528774611490330832914427012133609381858883209331620600381643899203346818011344452902820405722564813418813594520195089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4437082734051886342081043720685119677084217077749818801897485681931253798185770895172000281551535612460338628375621254967161763099885973 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-227146662538584162622856559744288655394664881970722950126823661167509268983761473110632418306761608081819762182348023003300646389198304449449149960803907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) + (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat))) = N3.frac (-227146662538584162622856559744288655394664881970722950126823661167509268983761473110632418306761608081819762182348023003300646389198304449449149960803907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-108755720211 : Int) * 274877906944 - (-27188930053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G005082P03AtanUp - q11EdgeS004G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-227146662538584162622856559744288655394664881970722950126823661167509268983761473110632418306761608081819762182348023003300646389198304449449149960803907 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) + (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P03AtanUp - q11EdgeS004G005082P03AtanDown)) = N3.frac (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082P03AtanSeries.lo = N3.frac (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82473238323da82a
  have hBridge53 : q11EdgeS004G005082P03AtanSeries.hi = N3.frac (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6068af63fb9447ff
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) - (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat))) = q11EdgeS004G005082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082P03AtanDown * q11EdgeS004G005082P03AtanH0) + (((-q11EdgeS004G005082P03AtanDown) * q11EdgeS004G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P03AtanUp - q11EdgeS004G005082P03AtanDown)) = q11EdgeS004G005082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_87d8c4eb80765e1d : q11EdgeS004G005082P03AtanShifted.lo = N3.frac (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d5a63d1a443e8a3 : q11EdgeS004G005082P03AtanShifted.hi = N3.frac (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanShifted_exact : atanS q11EdgeS004G005082P03AtanReduced = q11EdgeS004G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P03AtanReduced q11EdgeS004G005082P03AtanRatio q11EdgeS004G005082P03AtanIndex q11EdgeS004G005082P03AtanSeries q11EdgeS004G005082P03AtanShifted
    q11EdgeS004G005082P03AtanIndex_exact q11EdgeS004G005082P03AtanRatio_exact q11EdgeS004G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P03AtanSeries.lo = N3.frac (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82473238323da82a
  have hBridge9 : q11EdgeS004G005082P03AtanSeries.hi = N3.frac (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6068af63fb9447ff
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-227146662538614911606203539316639277027649229850085143751172467411806418559537256699453845699065150043770914324142373149995289444495226880467432170596797 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G005082P03AtanSeries.lo) = N3.frac (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-227146662536488773801359240551661820775380711458725524520925405677884966518347591719716065701562998425538067474464211945012373750157276217106049341314627 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G005082P03AtanSeries.hi) = N3.frac (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P03AtanShifted.lo = N3.frac (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87d8c4eb80765e1d
  have hBridge21 : q11EdgeS004G005082P03AtanShifted.hi = N3.frac (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d5a63d1a443e8a3
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G005082P03AtanSeries.lo) = q11EdgeS004G005082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G005082P03AtanSeries.hi) = q11EdgeS004G005082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_635f9699f1c87cb9 : q11EdgeS004G005082P03AtanPositive.lo = N3.frac (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93ea9dd927e7807d : q11EdgeS004G005082P03AtanPositive.hi = N3.frac (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P03AtanPositive_exact : atanP q11EdgeS004G005082P03AtanMagnitude = q11EdgeS004G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P03AtanMagnitude q11EdgeS004G005082P03AtanReduced q11EdgeS004G005082P03AtanShifted q11EdgeS004G005082P03AtanPositive
    q11EdgeS004G005082P03AtanReduced_exact q11EdgeS004G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03AtanMagnitude = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32823898772500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32823898772499999999 rfl
  have hInt7 : (1 : Int) * 32823898772500000000 < (85884679590769421271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53060780818269421270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P03AtanShifted.lo = N3.frac (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87d8c4eb80765e1d
  have hBridge24 : q11EdgeS004G005082P03AtanShifted.hi = N3.frac (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d5a63d1a443e8a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (16041814647885720808294646052104929770800568866776767224420602268109329861723144743081487732173274845593552273219988048839235381497935722626724723096935806370307505929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P03AtanShifted.hi) = N3.frac (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (80209073239225839739491475658194859885022637327339045206632574243094094033535499710454667791880741765329712389904749889196622310463338268803344544756901122319218246867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P03AtanShifted.lo) = N3.frac (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P03AtanPositive.lo = N3.frac (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_635f9699f1c87cb9
  have hBridge46 : q11EdgeS004G005082P03AtanPositive.hi = N3.frac (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93ea9dd927e7807d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P03AtanShifted.hi) = q11EdgeS004G005082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P03AtanShifted.lo) = q11EdgeS004G005082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P03AtanValue_exact : atanI q11EdgeS004G005082P03AtanArgument = q11EdgeS004G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P03AtanArgument q11EdgeS004G005082P03AtanMagnitude q11EdgeS004G005082P03AtanPositive q11EdgeS004G005082P03AtanValue
    q11EdgeS004G005082P03AtanMagnitude_exact q11EdgeS004G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03AtanArgument = N3.frac (85884679590769421271) (32823898772500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32823898772500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32823898772499999999 rfl
  have hInt7 : (0 : Int) * 32823898772500000000 ≤ (85884679590769421271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85884679590769421271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P03AtanPositive.lo = N3.frac (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_635f9699f1c87cb9
  have hBridge10 : q11EdgeS004G005082P03AtanPositive.hi = N3.frac (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_93ea9dd927e7807d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1325725997759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16633166937663573516190221449865634891597124355189025446287135748075191597283218699991339362000556729260793823569655853409093303690019834805606518975428900630491561984 rfl
  have hInt13 : (52984455796687732051741752799365416849668026202667193435940992667166633546582207147865752703009437683966408169555062038166347712442477559908064636408881321285094080759 : Int) * 1099511627776 < ((1325725997759 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27310321640143885878367293305144732684167126687418357519478715891401330269946888286983407016904129471018707461544019561692611091457961668826218786624571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P03AtanPositive.lo) = N3.frac (1325725997759) 1099511627776 := root129_rdn_cert (1325725997759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1325725997761 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86390100734013412476897937432896425159032389110001793006050933376181543787490264194355595007588941095946814820610447026972674006890352578640894842646193429902197260287 rfl
  have hInt17 : (264922278983641424561789105813602059702184275888756017284569506709350907582135406035268447430713573557144458483443117700838280691366570029248144862650884053548585319213 : Int) * 1099511627776 ≤ (1325725997761 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133327342155023884495889636342155412719788866103035121822778324821201065548660270740518136886934489905450691604957930048535847968849554939518231685353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G005082P03AtanPositive.hi) = N3.frac (1325725997761) 1099511627776 := root129_rup_cert (1325725997761 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P03AtanValue.lo = N3.frac (1325725997759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P03AtanValue.hi = N3.frac (1325725997761) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1325725997759 : Int) * 1099511627776 = (1325725997759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P03AtanPositive.lo) = q11EdgeS004G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1325725997761 : Int) * 1099511627776 = (1325725997761 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P03AtanPositive.hi) = q11EdgeS004G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P03 : EV := ⟨⟨((-7863134807 : Rat) / 549755813888), ((-15726269427 : Rat) / 1099511627776)⟩, ⟨((1165860429227 : Rat) / 2199023255552), ((291465107365 : Rat) / 549755813888)⟩, ⟨((1325725997759 : Rat) / 1099511627776), ((1325725997761 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P03AtU_exact : edge q11EdgeS004G005082P03U q11EdgeS004G005082Y = q11EdgeS004G005082P03 := by
  refine q11Edge082_exact q11EdgeS004G005082P03U q11EdgeS004G005082Y q11EdgeS004G005082P03LogArgument q11EdgeS004G005082P03AtanArgument q11EdgeS004G005082P03LogValue q11EdgeS004G005082P03AtanValue q11EdgeS004G005082P03
    q11EdgeS004G005082P03LogArgument_exact q11EdgeS004G005082P03AtanArgument_exact q11EdgeS004G005082P03LogValue_exact q11EdgeS004G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P03U = N3.frac (85884679590769421271) (54109030455663801250) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (54109030455663801250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54109030455663801249 rfl
  have hInt18 : (0 : Int) * 54109030455663801250 ≤ (85884679590769421271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85884679590769421271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P03LogValue.lo = N3.frac (1165860429227) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082P03LogValue.hi = N3.frac (291465107365) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1165860429227 : Int) * (2199023255552 : Int) = (1165860429227 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) = N3.frac (1165860429227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (291465107365 : Int) * (549755813888 : Int) = (291465107365 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) = N3.frac (291465107365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P03AtanValue.lo = N3.frac (1325725997759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P03AtanValue.hi = N3.frac (1325725997761) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1165860429227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1033162826325 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1033162826325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (85884679590769421271 : Int) * (-1033162826325 : Int) * (4759480652295045208878979481600 : Int) = (-3549314332160655186469237350363 : Int) * 54109030455663801250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3549314332160655186469237350363) (4759480652295045208878979481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1325725997759 : Int) * (371834425960550406943670272 : Int) = (271971849690706111567671875 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.lo) = N3.frac (271971849690706111567671875) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4759480652295045208878979481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3549314332160655186469237350363 : Int) * 371834425960550406943670272 + (271971849690706111567671875 : Int) * 4759480652295045208878979481600) * (4759480652295045208878979481600 : Int) = (-68074656119616958403037350363 : Int) * 4759480652295045208878979481600 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.lo)) = N3.frac (-68074656119616958403037350363) (4759480652295045208878979481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((291465107365 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-258290706523 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-258290706523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (54109030455663801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (29746754076844032555493621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (85884679590769421271 : Int) * (-258290706523 : Int) * (29746754076844032555493621760000 : Int) = (-22183214571001312329270414650733 : Int) * 54109030455663801250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-22183214571001312329270414650733) (29746754076844032555493621760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1325725997761 : Int) * (371834425960550406943670272 : Int) = (271971849691116410302328125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.hi) = N3.frac (271971849691116410302328125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (29746754076844032555493621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (29746754076844032555493621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-22183214571001312329270414650733 : Int) * 371834425960550406943670272 + (271971849691116410302328125 : Int) * 29746754076844032555493621760000) * (29746754076844032555493621760000 : Int) = (-425466595711999505084164650733 : Int) * 29746754076844032555493621760000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.hi)) = N3.frac (-425466595711999505084164650733) (29746754076844032555493621760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4759480652295045208878979481600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-15726269614 : Int) * 4759480652295045208878979481600 ≤ (-68074656119616958403037350363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236987131812099464667397619712 rfl
  have hInt80 : (-68074656119616958403037350363 : Int) * 1099511627776 < ((-15726269614 : Int)+1) * 4759480652295045208878979481600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4522493520482945744211581861887 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.lo))) = N3.frac (-15726269614) 1099511627776 := root129_rdn_cert (-15726269614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (29746754076844032555493621760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-15726269427 : Int)-1) * 29746754076844032555493621760000 < (-425466595711999505084164650733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5292794370899794324644211720191 rfl
  have hInt84 : (-425466595711999505084164650733 : Int) * 1099511627776 ≤ (-15726269427 : Int) * 29746754076844032555493621760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24453959705944238230849410039808 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.hi))) = N3.frac (-15726269427) 1099511627776 := root129_rup_cert (-15726269427 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P03.g.lo = N3.frac (-7863134807) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-15726269614 : Int) * 549755813888 = (-7863134807 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.lo))) = q11EdgeS004G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P03.g.hi = N3.frac (-15726269427) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-15726269427 : Int) * 1099511627776 = (-15726269427 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P03AtanValue.hi))) = q11EdgeS004G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P03.l.lo = N3.frac (1165860429227) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1165860429227 : Int) * 2199023255552 = (1165860429227 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.lo) = q11EdgeS004G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P03.l.hi = N3.frac (291465107365) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (291465107365 : Int) * 549755813888 = (291465107365 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P03LogValue.hi) = q11EdgeS004G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P03.a.lo = N3.frac (1325725997759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1325725997759 : Int) * 1099511627776 = (1325725997759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P03AtanValue.lo = q11EdgeS004G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P03.a.hi = N3.frac (1325725997761) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1325725997761 : Int) * 1099511627776 = (1325725997761 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P03AtanValue.hi = q11EdgeS004G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P03_exact : edge (q11EdgeS004G005082X - pinnedEdge 3) q11EdgeS004G005082Y = q11EdgeS004G005082P03 := by
  rw [q11EdgeS004G005082P03U_exact]
  exact q11EdgeS004G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
