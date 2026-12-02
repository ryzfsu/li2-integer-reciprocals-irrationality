/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G028.Coordinates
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
def q11EdgeS000G028082P07U : Rat := ((800494051498279511243 : Rat) / 625298736278011675625)
def q11EdgeS000G028082P07LogArgument : Rat := ((641769853306330812809364764610562963405049 : Rat) / 390998509590878394800399511783820219140625)
def q11EdgeS000G028082P07AtanArgument : Rat := ((800494051498279511243 : Rat) / 31291002256250000000)
theorem q11EdgeS000G028082P07U_exact : q11EdgeS000G028082X - pinnedEdge 7 = q11EdgeS000G028082P07U := by
  have hBridge1 : q11EdgeS000G028082X = N3.frac (12031641038488341170569) (5002389890224093405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002389890224093405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031641038488341170569 : Int) * 32 - (36 : Int) * 5002389890224093405000) * (625298736278011675625 : Int) = (800494051498279511243 : Int) * 5002389890224093405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G028082X - pinnedEdge 7) = N3.frac (800494051498279511243) (625298736278011675625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G028082P07U = N3.frac (800494051498279511243) (625298736278011675625) := rfl
  have hInt9 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800494051498279511243 : Int) * 625298736278011675625 = (800494051498279511243 : Int) * 625298736278011675625 := rfl
  have hBridge12 : (q11EdgeS000G028082X - pinnedEdge 7) = q11EdgeS000G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G028082P07LogArgument_exact : q11EdgeS000G028082P07U ^ 2 + q11EdgeS000G028082Y ^ 2 = q11EdgeS000G028082P07LogArgument := by
  have hBridge1 : q11EdgeS000G028082P07U = N3.frac (800494051498279511243) (625298736278011675625) := rfl
  have hInt2 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800494051498279511243 : Int) * (800494051498279511243 : Int) * (390998509590878394800399511783820219140625 : Int) = (640790726484130170218700702110562963405049 : Int) * 625298736278011675625 * 625298736278011675625 := rfl
  have hBridge6 : (q11EdgeS000G028082P07U * q11EdgeS000G028082P07U) = N3.frac (640790726484130170218700702110562963405049) (390998509590878394800399511783820219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07U ^ 2) = (q11EdgeS000G028082P07U * q11EdgeS000G028082P07U) := pow_two q11EdgeS000G028082P07U
  have hBridge8 : (q11EdgeS000G028082P07U ^ 2) = N3.frac (640790726484130170218700702110562963405049) (390998509590878394800399511783820219140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt10 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50065603610000000 : Int) * (50065603610000000 : Int) * (1000956184552648690689022750166579761 : Int) = (2506564664833645032100000000000000 : Int) * 1000477978044818681 * 1000477978044818681 := rfl
  have hBridge14 : (q11EdgeS000G028082Y * q11EdgeS000G028082Y) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G028082Y ^ 2) = (q11EdgeS000G028082Y * q11EdgeS000G028082Y) := pow_two q11EdgeS000G028082Y
  have hBridge16 : (q11EdgeS000G028082Y ^ 2) = N3.frac (2506564664833645032100000000000000) (1000956184552648690689022750166579761) := hBridge15.trans hBridge14
  have hInt17 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000956184552648690689022750166579761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640790726484130170218700702110562963405049 : Int) * 1000956184552648690689022750166579761 + (2506564664833645032100000000000000 : Int) * 390998509590878394800399511783820219140625) * (390998509590878394800399511783820219140625 : Int) = (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 * 1000956184552648690689022750166579761 := rfl
  have hBridge21 : ((q11EdgeS000G028082P07U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G028082P07LogArgument = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := rfl
  have hInt23 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 = (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 := rfl
  have hBridge26 : ((q11EdgeS000G028082P07U ^ 2) + (q11EdgeS000G028082Y ^ 2)) = q11EdgeS000G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G028082P07AtanArgument_exact : q11EdgeS000G028082P07U / q11EdgeS000G028082Y = q11EdgeS000G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G028082P07U = N3.frac (800494051498279511243) (625298736278011675625) := rfl
  have hBridge2 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
  have hInt3 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (50065603610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800494051498279511243 : Int) * 1000477978044818681 * (31291002256250000000 : Int) = (800494051498279511243 : Int) * 625298736278011675625 * (50065603610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G028082P07U / q11EdgeS000G028082Y) = N3.frac (800494051498279511243) (31291002256250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G028082P07AtanArgument = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hInt10 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800494051498279511243 : Int) * 31291002256250000000 = (800494051498279511243 : Int) * 31291002256250000000 := rfl
  have hBridge13 : (q11EdgeS000G028082P07U / q11EdgeS000G028082Y) = q11EdgeS000G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G028082P07LogK : Int := 1
def q11EdgeS000G028082P07LogDown : Rat := ((902347961383 : Rat) / 1099511627776)
def q11EdgeS000G028082P07LogUp : Rat := ((112793495173 : Rat) / 137438953472)
def q11EdgeS000G028082P07LogY : Rat := ((-197163666393 : Rat) / 2001859589159)
theorem q11EdgeS000G028082P07LogK_exact : logRed q11EdgeS000G028082P07LogArgument = q11EdgeS000G028082P07LogK := by
  have hBridge1 : q11EdgeS000G028082P07LogArgument = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := rfl
  have hInt2 : (390998509590878394800399511783820219140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36764792797505115994994290669031050126301 : Int) * 641769853306330812809364764610562963405049 + (60344311044000314267868807027268019311766 : Int) * 390998509590878394800399511783820219140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G028082P07LogArgument.num = (641769853306330812809364764610562963405049 : Int) ∧ q11EdgeS000G028082P07LogArgument.den = (390998509590878394800399511783820219140625 : Nat) := N3.canonical hInt2 (-36764792797505115994994290669031050126301) (60344311044000314267868807027268019311766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641769853306330812809364764610562963405049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641769853306330812809364764610562963405049 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641769853306330812809364764610562963405049 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390998509590878394800399511783820219140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390998509590878394800399511783820219140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390998509590878394800399511783820219140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641769853306330812809364764610562963405049 : Int) * 1 * (390998509590878394800399511783820219140625 : Int) = (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G028082P07LogArgument / pow2z (0 : Int)) = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390998509590878394800399511783820219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390998509590878394800399511783820219140624 rfl
  have hInt41 : (4 : Int) * 390998509590878394800399511783820219140625 < (641769853306330812809364764610562963405049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361315521555478859226496246696408013652646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G028082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G028082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641769853306330812809364764610562963405049 : Int) - (Nat.log2 390998509590878394800399511783820219140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G028082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G028082P07LogDown_exact : rdn (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK) = q11EdgeS000G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogArgument = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := rfl
  have hInt10 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781997019181756789600799023567640438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641769853306330812809364764610562963405049 : Int) * 1 * (781997019181756789600799023567640438281250 : Int) = (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK) = N3.frac (641769853306330812809364764610562963405049) (781997019181756789600799023567640438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781997019181756789600799023567640438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902347961383 : Int) * 781997019181756789600799023567640438281250 ≤ (641769853306330812809364764610562963405049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167541717169950609341841526585175714072274 rfl
  have hInt18 : (641769853306330812809364764610562963405049 : Int) * 1099511627776 < ((902347961383 : Int)+1) * 781997019181756789600799023567640438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614455302011806180258957496982464724208975 rfl
  have hBridge19 : (rdn (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK)) = N3.frac (902347961383) 1099511627776 := root129_rdn_cert (902347961383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P07LogDown = N3.frac (902347961383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902347961383 : Int) * 1099511627776 = (902347961383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK)) = q11EdgeS000G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P07LogUp_exact : rup (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK) = q11EdgeS000G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogArgument = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := rfl
  have hInt10 : (390998509590878394800399511783820219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781997019181756789600799023567640438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641769853306330812809364764610562963405049 : Int) * 1 * (781997019181756789600799023567640438281250 : Int) = (641769853306330812809364764610562963405049 : Int) * 390998509590878394800399511783820219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK) = N3.frac (641769853306330812809364764610562963405049) (781997019181756789600799023567640438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781997019181756789600799023567640438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902347961384 : Int)-1) * 781997019181756789600799023567640438281250 < (641769853306330812809364764610562963405049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167541717169950609341841526585175714072273 rfl
  have hInt18 : (641769853306330812809364764610562963405049 : Int) * 1099511627776 ≤ (902347961384 : Int) * 781997019181756789600799023567640438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614455302011806180258957496982464724208976 rfl
  have hBridge19 : (rup (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK)) = N3.frac (902347961384) 1099511627776 := root129_rup_cert (902347961384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G028082P07LogUp = N3.frac (112793495173) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902347961384 : Int) * 137438953472 = (112793495173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G028082P07LogArgument / pow2z q11EdgeS000G028082P07LogK)) = q11EdgeS000G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G028082P07LogY_exact : logCoordinate q11EdgeS000G028082P07LogDown = q11EdgeS000G028082P07LogY := by
  have hBridge1 : q11EdgeS000G028082P07LogDown = N3.frac (902347961383) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902347961383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197163666393 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G028082P07LogDown - (1 : Rat)) = N3.frac (-197163666393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902347961383 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001859589159 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G028082P07LogDown + (1 : Rat)) = N3.frac (2001859589159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197163666393 : Int) * 1099511627776 * (2001859589159 : Int) = (-197163666393 : Int) * 1099511627776 * (2001859589159 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G028082P07LogDown - (1 : Rat)) / (q11EdgeS000G028082P07LogDown + (1 : Rat))) = N3.frac (-197163666393) (2001859589159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G028082P07LogDown = ((q11EdgeS000G028082P07LogDown - (1 : Rat)) / (q11EdgeS000G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G028082P07LogDown = N3.frac (-197163666393) (2001859589159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt23 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197163666393 : Int) * 2001859589159 = (-197163666393 : Int) * 2001859589159 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G028082P07LogDown = q11EdgeS000G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G028082P07LogH0 : Rat := ((399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372 : Rat) / 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385)
def q11EdgeS000G028082P07LogH1 : Rat := ((99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089 : Rat) / 297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755)
def q11EdgeS000G028082P07LogH2 : Rat := ((4990153357962042149712507264084914839879379280863298687559727837279216923232 : Rat) / 24777780752872182517811537342564756467858561244435809468784670203715372680785)
def q11EdgeS000G028082P07LogH3 : Rat := ((177998879906091864922864304425250042386289975573335 : Rat) / 1236588422166702835259741753345339900704751669677997)
def q11EdgeS000G028082P07LogH4 : Rat := ((44431721563896014752274132 : Rat) / 396736739656076186762400819)
def q11EdgeS000G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P07LogP1 : Rat := ((38873511345530197630449 : Rat) / 4007441814707840270327281)
def q11EdgeS000G028082P07LogP2 : Rat := ((1511149884331064996229983747415143734371941601 : Rat) / 16059589898268867990386256536952466242918852852961)
def q11EdgeS000G028082P07LogP3 : Rat := ((58743702173340300954804266528749948884038628812813715857081607408849 : Rat) / 64357872085382292254055941149518847968463795440093011607232909620039929041)
def q11EdgeS000G028082P07LogP4 : Rat := ((2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201 : Rat) / 257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521)
def q11EdgeS000G028082P07LogP5 : Rat := ((88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249 : Rat) / 1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401)
def q11EdgeS000G028082P07LogP6 : Rat := ((3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801 : Rat) / 4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681)
theorem q11EdgeS000G028082P07LogH6_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 6 0 = q11EdgeS000G028082P07LogH6 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G028082P07LogH5_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 5 1 = q11EdgeS000G028082P07LogH5 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4007441814707840270327281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH6)) = q11EdgeS000G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 5 0 q11EdgeS000G028082P07LogH6 q11EdgeS000G028082P07LogH5 q11EdgeS000G028082P07LogH6_exact hBridge32
theorem q11EdgeS000G028082P07LogH4_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 4 2 = q11EdgeS000G028082P07LogH4 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH4 = N3.frac (44431721563896014752274132) (396736739656076186762400819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44081859961786242973600091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (1 : Int) * (44081859961786242973600091 : Int) = (38873511345530197630449 : Int) * 4007441814707840270327281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH5) = N3.frac (38873511345530197630449) (44081859961786242973600091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44081859961786242973600091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396736739656076186762400819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44081859961786242973600091 + (38873511345530197630449 : Int) * 9) * (396736739656076186762400819 : Int) = (44431721563896014752274132 : Int) * 9 * 44081859961786242973600091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH5)) = N3.frac (44431721563896014752274132) (396736739656076186762400819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396736739656076186762400819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396736739656076186762400819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44431721563896014752274132 : Int) * 396736739656076186762400819 = (44431721563896014752274132 : Int) * 396736739656076186762400819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH5)) = q11EdgeS000G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 4 1 q11EdgeS000G028082P07LogH5 q11EdgeS000G028082P07LogH4 q11EdgeS000G028082P07LogH5_exact hBridge32
theorem q11EdgeS000G028082P07LogH3_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 3 3 = q11EdgeS000G028082P07LogH3 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH3 = N3.frac (177998879906091864922864304425250042386289975573335) (1236588422166702835259741753345339900704751669677997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH4 = N3.frac (44431721563896014752274132) (396736739656076186762400819) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396736739656076186762400819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176655488880957547894248821906477128672107381382571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (44431721563896014752274132 : Int) * (176655488880957547894248821906477128672107381382571 : Int) = (191913003590616718373640359824701959168942027252 : Int) * 4007441814707840270327281 * 396736739656076186762400819 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH4) = N3.frac (191913003590616718373640359824701959168942027252) (176655488880957547894248821906477128672107381382571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176655488880957547894248821906477128672107381382571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1236588422166702835259741753345339900704751669677997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176655488880957547894248821906477128672107381382571 + (191913003590616718373640359824701959168942027252 : Int) * 7) * (1236588422166702835259741753345339900704751669677997 : Int) = (177998879906091864922864304425250042386289975573335 : Int) * 7 * 176655488880957547894248821906477128672107381382571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH4)) = N3.frac (177998879906091864922864304425250042386289975573335) (1236588422166702835259741753345339900704751669677997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1236588422166702835259741753345339900704751669677997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236588422166702835259741753345339900704751669677997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177998879906091864922864304425250042386289975573335 : Int) * 1236588422166702835259741753345339900704751669677997 = (177998879906091864922864304425250042386289975573335 : Int) * 1236588422166702835259741753345339900704751669677997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH4)) = q11EdgeS000G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 3 2 q11EdgeS000G028082P07LogH4 q11EdgeS000G028082P07LogH3 q11EdgeS000G028082P07LogH4_exact hBridge32
theorem q11EdgeS000G028082P07LogH2_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 2 4 = q11EdgeS000G028082P07LogH2 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH2 = N3.frac (4990153357962042149712507264084914839879379280863298687559727837279216923232) (24777780752872182517811537342564756467858561244435809468784670203715372680785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH3 = N3.frac (177998879906091864922864304425250042386289975573335) (1236588422166702835259741753345339900704751669677997) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1236588422166702835259741753345339900704751669677997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4955556150574436503562307468512951293571712248887161893756934040743074536157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (177998879906091864922864304425250042386289975573335 : Int) * (4955556150574436503562307468512951293571712248887161893756934040743074536157 : Int) = (6919441477521129230039959114392709261533406395227358760558759307228477415 : Int) * 4007441814707840270327281 * 1236588422166702835259741753345339900704751669677997 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH3) = N3.frac (6919441477521129230039959114392709261533406395227358760558759307228477415) (4955556150574436503562307468512951293571712248887161893756934040743074536157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4955556150574436503562307468512951293571712248887161893756934040743074536157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24777780752872182517811537342564756467858561244435809468784670203715372680785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4955556150574436503562307468512951293571712248887161893756934040743074536157 + (6919441477521129230039959114392709261533406395227358760558759307228477415 : Int) * 5) * (24777780752872182517811537342564756467858561244435809468784670203715372680785 : Int) = (4990153357962042149712507264084914839879379280863298687559727837279216923232 : Int) * 5 * 4955556150574436503562307468512951293571712248887161893756934040743074536157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH3)) = N3.frac (4990153357962042149712507264084914839879379280863298687559727837279216923232) (24777780752872182517811537342564756467858561244435809468784670203715372680785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24777780752872182517811537342564756467858561244435809468784670203715372680785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24777780752872182517811537342564756467858561244435809468784670203715372680785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4990153357962042149712507264084914839879379280863298687559727837279216923232 : Int) * 24777780752872182517811537342564756467858561244435809468784670203715372680785 = (4990153357962042149712507264084914839879379280863298687559727837279216923232 : Int) * 24777780752872182517811537342564756467858561244435809468784670203715372680785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH3)) = q11EdgeS000G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 2 3 q11EdgeS000G028082P07LogH3 q11EdgeS000G028082P07LogH2 q11EdgeS000G028082P07LogH3_exact hBridge32
theorem q11EdgeS000G028082P07LogH1_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 1 5 = q11EdgeS000G028082P07LogH1 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH1 = N3.frac (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089) (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH2 = N3.frac (4990153357962042149712507264084914839879379280863298687559727837279216923232) (24777780752872182517811537342564756467858561244435809468784670203715372680785) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24777780752872182517811537342564756467858561244435809468784670203715372680785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (4990153357962042149712507264084914839879379280863298687559727837279216923232 : Int) * (99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585 : Int) = (193984783176673059072185934854262481529406430634627386068667357062819852291459930326931866738691168 : Int) * 4007441814707840270327281 * 24777780752872182517811537342564756467858561244435809468784670203715372680785 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH2) = N3.frac (193984783176673059072185934854262481529406430634627386068667357062819852291459930326931866738691168) (99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585 + (193984783176673059072185934854262481529406430634627386068667357062819852291459930326931866738691168 : Int) * 3) * (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 : Int) = (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089 : Int) * 3 * 99295514664723095845540900329694206240311342832537124078775012291262176323183243394449649098289995585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH2)) = N3.frac (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089) (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089 : Int) * 297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 = (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089 : Int) * 297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH2)) = q11EdgeS000G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 1 4 q11EdgeS000G028082P07LogH2 q11EdgeS000G028082P07LogH1 q11EdgeS000G028082P07LogH2_exact hBridge32
theorem q11EdgeS000G028082P07LogH0_exact : hsum (q11EdgeS000G028082P07LogY ^ 2) 0 6 = q11EdgeS000G028082P07LogH0 := by
  have hBridge1 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt2 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge6 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge8 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G028082P07LogH0 = N3.frac (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372) (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G028082P07LogH1 = N3.frac (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089) (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755) := rfl
  have hInt19 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38873511345530197630449 : Int) * (99877469014253115022757458134256993684899562124441006236981014362450635880057623185430444698506069089 : Int) * (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) = (1294195974962803076981784134452661608722787287331643287509144503447956433285418612578968427427421642133949188915411094696987 : Int) * 4007441814707840270327281 * 297886543994169287536622700989082618720934028497611372236325036873786528969549730183348947294869986755 := rfl
  have hBridge23 : ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH1) = N3.frac (1294195974962803076981784134452661608722787287331643287509144503447956433285418612578968427427421642133949188915411094696987) (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 + (1294195974962803076981784134452661608722787287331643287509144503447956433285418612578968427427421642133949188915411094696987 : Int) * 1) * (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) = (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372 : Int) * 1 * 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH1)) = N3.frac (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372) (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372 : Int) * 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 = (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372 : Int) * 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G028082P07LogY ^ 2) * q11EdgeS000G028082P07LogH1)) = q11EdgeS000G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 0 5 q11EdgeS000G028082P07LogH1 q11EdgeS000G028082P07LogH0 q11EdgeS000G028082P07LogH1_exact hBridge32
theorem q11EdgeS000G028082P07LogP0_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P07LogP0 := by
  have hBridge1 : q11EdgeS000G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G028082P07LogP1_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P07LogP1 := by
  have hBridge1 : q11EdgeS000G028082P07LogP1 = N3.frac (38873511345530197630449) (4007441814707840270327281) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38873511345530197630449 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 1 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP0 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38873511345530197630449 : Int) * 4007441814707840270327281 = (38873511345530197630449 : Int) * 4007441814707840270327281 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP0 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 0 q11EdgeS000G028082P07LogP0 q11EdgeS000G028082P07LogP1 q11EdgeS000G028082P07LogP0_exact hBridge19
theorem q11EdgeS000G028082P07LogP2_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P07LogP2 := by
  have hBridge1 : q11EdgeS000G028082P07LogP2 = N3.frac (1511149884331064996229983747415143734371941601) (16059589898268867990386256536952466242918852852961) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP1 = N3.frac (38873511345530197630449) (4007441814707840270327281) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16059589898268867990386256536952466242918852852961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38873511345530197630449 : Int) * (38873511345530197630449 : Int) * (16059589898268867990386256536952466242918852852961 : Int) = (1511149884331064996229983747415143734371941601 : Int) * 4007441814707840270327281 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP1 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (1511149884331064996229983747415143734371941601) (16059589898268867990386256536952466242918852852961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16059589898268867990386256536952466242918852852961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16059589898268867990386256536952466242918852852961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1511149884331064996229983747415143734371941601 : Int) * 16059589898268867990386256536952466242918852852961 = (1511149884331064996229983747415143734371941601 : Int) * 16059589898268867990386256536952466242918852852961 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP1 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 1 q11EdgeS000G028082P07LogP1 q11EdgeS000G028082P07LogP2 q11EdgeS000G028082P07LogP1_exact hBridge19
theorem q11EdgeS000G028082P07LogP3_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P07LogP3 := by
  have hBridge1 : q11EdgeS000G028082P07LogP3 = N3.frac (58743702173340300954804266528749948884038628812813715857081607408849) (64357872085382292254055941149518847968463795440093011607232909620039929041) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP2 = N3.frac (1511149884331064996229983747415143734371941601) (16059589898268867990386256536952466242918852852961) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (16059589898268867990386256536952466242918852852961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64357872085382292254055941149518847968463795440093011607232909620039929041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1511149884331064996229983747415143734371941601 : Int) * (38873511345530197630449 : Int) * (64357872085382292254055941149518847968463795440093011607232909620039929041 : Int) = (58743702173340300954804266528749948884038628812813715857081607408849 : Int) * 16059589898268867990386256536952466242918852852961 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP2 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (58743702173340300954804266528749948884038628812813715857081607408849) (64357872085382292254055941149518847968463795440093011607232909620039929041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64357872085382292254055941149518847968463795440093011607232909620039929041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64357872085382292254055941149518847968463795440093011607232909620039929041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58743702173340300954804266528749948884038628812813715857081607408849 : Int) * 64357872085382292254055941149518847968463795440093011607232909620039929041 = (58743702173340300954804266528749948884038628812813715857081607408849 : Int) * 64357872085382292254055941149518847968463795440093011607232909620039929041 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP2 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 2 q11EdgeS000G028082P07LogP2 q11EdgeS000G028082P07LogP3 q11EdgeS000G028082P07LogP2_exact hBridge19
theorem q11EdgeS000G028082P07LogP4_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P07LogP4 := by
  have hBridge1 : q11EdgeS000G028082P07LogP4 = N3.frac (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201) (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP3 = N3.frac (58743702173340300954804266528749948884038628812813715857081607408849) (64357872085382292254055941149518847968463795440093011607232909620039929041) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (64357872085382292254055941149518847968463795440093011607232909620039929041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58743702173340300954804266528749948884038628812813715857081607408849 : Int) * (38873511345530197630449 : Int) * (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 : Int) = (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201 : Int) * 64357872085382292254055941149518847968463795440093011607232909620039929041 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP3 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201) (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201 : Int) * 257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 = (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201 : Int) * 257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP3 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 3 q11EdgeS000G028082P07LogP3 q11EdgeS000G028082P07LogP4 q11EdgeS000G028082P07LogP3_exact hBridge19
theorem q11EdgeS000G028082P07LogP5_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P07LogP5 := by
  have hBridge1 : q11EdgeS000G028082P07LogP5 = N3.frac (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249) (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP4 = N3.frac (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201) (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2283573972913791117408404786185318660967984392005505017615805154314599100276496822554443201 : Int) * (38873511345530197630449 : Int) * (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 : Int) = (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249 : Int) * 257910427700579469728677663194010925299509981383213309295519512444836821618657775050518569086467521 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP4 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249) (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249 : Int) * 1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 = (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249 : Int) * 1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP4 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 4 q11EdgeS000G028082P07LogP4 q11EdgeS000G028082P07LogP5 q11EdgeS000G028082P07LogP4_exact hBridge19
theorem q11EdgeS000G028082P07LogP6_exact : (q11EdgeS000G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P07LogP6 := by
  have hBridge1 : q11EdgeS000G028082P07LogP6 = N3.frac (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801) (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681) := rfl
  have hBridge2 : q11EdgeS000G028082P07LogP5 = N3.frac (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249) (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401) := rfl
  have hBridge3 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hInt4 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge8 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge10 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge9.trans hBridge8
  have hInt11 : (1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88770538744421727218929751412730564411011636388246133514035361216861523719994073100080585610276658749466758627249 : Int) * (38873511345530197630449 : Int) * (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 : Int) = (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801 : Int) * 1033561032416485425884452936108965549708575883140204639085117385560745923920236907766605272486091988066810685220058846740401 * 4007441814707840270327281 := rfl
  have hBridge15 : (q11EdgeS000G028082P07LogP5 * (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801) (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801 : Int) * 4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 = (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801 : Int) * 4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 := rfl
  have hBridge19 : (q11EdgeS000G028082P07LogP5 * (q11EdgeS000G028082P07LogY ^ 2)) = q11EdgeS000G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07LogY ^ 2) 5 q11EdgeS000G028082P07LogP5 q11EdgeS000G028082P07LogP6 q11EdgeS000G028082P07LogP5_exact hBridge19
def q11EdgeS000G028082P07LogPositive : QI := ⟨((68104575859 : Rat) / 137438953472), ((272418303437 : Rat) / 549755813888)⟩
theorem q11EdgeS000G028082P07LogPositive_exact : logPos q11EdgeS000G028082P07LogArgument q11EdgeS000G028082P07LogK = q11EdgeS000G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G028082P07LogArgument q11EdgeS000G028082P07LogK q11EdgeS000G028082P07LogDown q11EdgeS000G028082P07LogUp q11EdgeS000G028082P07LogY q11EdgeS000G028082P07LogH0 q11EdgeS000G028082P07LogP6 q11EdgeS000G028082P07LogPositive
    q11EdgeS000G028082P07LogDown_exact q11EdgeS000G028082P07LogUp_exact q11EdgeS000G028082P07LogY_exact q11EdgeS000G028082P07LogH0_exact q11EdgeS000G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07LogDown = N3.frac (902347961383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G028082P07LogUp = N3.frac (112793495173) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G028082P07LogY = N3.frac (-197163666393) (2001859589159) := rfl
  have hBridge7 : q11EdgeS000G028082P07LogH0 = N3.frac (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372) (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385) := rfl
  have hBridge8 : q11EdgeS000G028082P07LogP6 = N3.frac (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801) (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902347961383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902347961382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001859589159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001859589158 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197163666393 : Int) * 1 < (0 : Int) * 2001859589159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197163666392 rfl
  have hBridge16 : q11EdgeS000G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G028082P07LogY) = N3.frac (197163666393) (2001859589159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197163666393) (2001859589159))
  have hInt18 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197163666393 : Int) * (399215193455309692042496164536404398246524502296310429335279337944335137142576628102721998334572837047856062998638067089751372 : Int) * (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) = (-78710731221439637076366280563637674279615671142450111924227616131922799383766881579683908614860020441863043780945867073034091898322041196 : Int) * 2001859589159 * 397920997480346888965514380401951736637801715008978786047770193440887180709291209490143029907145415405722113809722655995054385 := rfl
  have hBridge22 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0) = N3.frac (-78710731221439637076366280563637674279615671142450111924227616131922799383766881579683908614860020441863043780945867073034091898322041196) (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78710731221439637076366280563637674279615671142450111924227616131922799383766881579683908614860020441863043780945867073034091898322041196 : Int) * (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) = (-157421462442879274152732561127275348559231342284900223848455232263845598767533763159367817229720040883726087561891734146068183796644082392 : Int) * 1 * 796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) = N3.frac (-157421462442879274152732561127275348559231342284900223848455232263845598767533763159367817229720040883726087561891734146068183796644082392) (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8291573697440660576735628405116414910240361616884433910953878290104728404059887488695947729364815864030462121551739627014966930083480841644826512182429924678279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197163666393 : Int) * (3450822545030105997805534537689039773916532445529097634746252415578967081824351977089642430457320260607606525249040886606365047843504801 : Int) * (8291573697440660576735628405116414910240361616884433910953878290104728404059887488695947729364815864030462121551739627014966930083480841644826512182429924678279 : Int) = (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 2001859589159 * 4141935699358429279196383313237554925954195073997128823698101439189764410209448984222761759777646794900067429835424339379645901889534143168315179681 := rfl
  have hBridge32 : ((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) = N3.frac (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793) (8291573697440660576735628405116414910240361616884433910953878290104728404059887488695947729364815864030462121551739627014966930083480841644826512182429924678279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001859589159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197163666393 : Int) * (-197163666393 : Int) * (4007441814707840270327281 : Int) = (38873511345530197630449 : Int) * 2001859589159 * 2001859589159 := rfl
  have hBridge37 : (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) = N3.frac (38873511345530197630449) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G028082P07LogY ^ 2) = (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogY) := pow_two q11EdgeS000G028082P07LogY
  have hBridge39 : (q11EdgeS000G028082P07LogY ^ 2) = N3.frac (38873511345530197630449) (4007441814707840270327281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4007441814707840270327281 - (38873511345530197630449 : Int) * 1) * (4007441814707840270327281 : Int) = (3968568303362310072696832 : Int) * 1 * 4007441814707840270327281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2)) = N3.frac (3968568303362310072696832) (4007441814707840270327281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8291573697440660576735628405116414910240361616884433910953878290104728404059887488695947729364815864030462121551739627014966930083480841644826512182429924678279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4007441814707840270327281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8211142689555083081297367715850465700860290361435199417171621939978026532364126362528619997724108736344353970756427059859509874397719955818290714086599439679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3968568303362310072696832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 4007441814707840270327281 * (8211142689555083081297367715850465700860290361435199417171621939978026532364126362528619997724108736344353970756427059859509874397719955818290714086599439679488 : Int) = (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 8291573697440660576735628405116414910240361616884433910953878290104728404059887488695947729364815864030462121551739627014966930083480841644826512182429924678279 * (3968568303362310072696832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))) = N3.frac (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793) (8211142689555083081297367715850465700860290361435199417171621939978026532364126362528619997724108736344353970756427059859509874397719955818290714086599439679488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8211142689555083081297367715850465700860290361435199417171621939978026532364126362528619997724108736344353970756427059859509874397719955818290714086599439679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * (4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 : Int) = (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 1 * 8211142689555083081297367715850465700860290361435199417171621939978026532364126362528619997724108736344353970756427059859509874397719955818290714086599439679488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2)))) = N3.frac (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793) (4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112793495173 : Int) * 1099511627776 - (902347961383 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902347961383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902347961383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902347961383 : Int) = (1 : Int) * 1099511627776 * (902347961383 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) / q11EdgeS000G028082P07LogDown) = N3.frac (1) (902347961383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157421462442879274152732561127275348559231342284900223848455232263845598767533763159367817229720040883726087561891734146068183796644082392 : Int) * 4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 - (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215) * (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) = (-28397173914557950323417778891290774768540850999572329259737265789820650297583241649331327641130010582912082204189693055230460868307482883696025832772175454183307 : Int) * 796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 * 4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) = N3.frac (-28397173914557950323417778891290774768540850999572329259737265789820650297583241649331327641130010582912082204189693055230460868307482883696025832772175454183307) (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28397173914557950323417778891290774768540850999572329259737265789820650297583241649331327641130010582912082204189693055230460868307482883696025832772175454183307 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) * (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Int) = (6790600601496792973444978391955520064431787808285551129344042649991002493450524061117107246538478460577443523358275190625727116833810140453573709339198375568759275388614689893 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogK : Rat) * L2.lo)) = N3.frac (6790600601496792973444978391955520064431787808285551129344042649991002493450524061117107246538478460577443523358275190625727116833810140453573709339198375568759275388614689893) (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157421462442879274152732561127275348559231342284900223848455232263845598767533763159367817229720040883726087561891734146068183796644082392 : Int) * 4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 + (680376825049759039092758801677961323156987346117659450431435476472181861668345267034312239214344794287197952422411828610074300203392264656257852793 : Int) * 796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215) * (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) = (-28397173914510323945664295758554281652423393706951340145509029628290449814230188919014543472437608726167078068589589198560892040304777682681788374246237404487797 : Int) * 796581964533746697321308408070557544787496309196779876633735800789620368127171490844027927710065571202569260048852436429993859491961412215 * 4105571344777541540648683857925232850430145180717599708585810969989013266182063181264309998862054368172176985378213529929754937198859977909145357043299719839744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) = N3.frac (-28397173914510323945664295758554281652423393706951340145509029628290449814230188919014543472437608726167078068589589198560892040304777682681788374246237404487797) (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902347961383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28397173914510323945664295758554281652423393706951340145509029628290449814230188919014543472437608726167078068589589198560892040304777682681788374246237404487797 : Int) * 902347961383 + (1 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) * (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) = (-28397173914351078285213113261816860600305616619400580492611476238971337211015257581362799713442587303089823840885474260933675024366602026187299079567783880908917 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 * 902347961383 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) / q11EdgeS000G028082P07LogDown)) = N3.frac (-28397173914351078285213113261816860600305616619400580492611476238971337211015257581362799713442587303089823840885474260933675024366602026187299079567783880908917) (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28397173914351078285213113261816860600305616619400580492611476238971337211015257581362799713442587303089823840885474260933675024366602026187299079567783880908917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040) * (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Int) = (6790600601516521828420522427537216395661754764919989826862471894239815080842233145810838878008566989321808186793676219943851128677407393400071452564901774511822066020530305947 : Int) * 143694997067213953922703935027383149765055081325115989800503383949615464316372211344250849960171902886026194488237473547541422801960099226820087496515490194391040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) / q11EdgeS000G028082P07LogDown)) + ((q11EdgeS000G028082P07LogK : Rat) * L2.hi)) = N3.frac (6790600601516521828420522427537216395661754764919989826862471894239815080842233145810838878008566989321808186793676219943851128677407393400071452564901774511822066020530305947) (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544836606872 : Int) * 13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 ≤ (6790600601496792973444978391955520064431787808285551129344042649991002493450524061117107246538478460577443523358275190625727116833810140453573709339198375568759275388614689893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3393601411084962995352517113096554002166675348457567155225551841441694212859763338464263958655759811051577799627432739218735205338577687672263270097827607233992661917885267968 rfl
  have hInt115 : (6790600601496792973444978391955520064431787808285551129344042649991002493450524061117107246538478460577443523358275190625727116833810140453573709339198375568759275388614689893 : Int) * 1099511627776 < ((544836606872 : Int)+1) * 13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10310221398822373613792068975788100020532211649253232042973089358587246399587232524901944114022987641305351453782665674967878144762902722600343340821694696766007338082114732031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogK : Rat) * L2.lo))) = N3.frac (544836606872) 1099511627776 := root129_rdn_cert (544836606872 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544836606874 : Int)-1) * 13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 < (6790600601516521828420522427537216395661754764919989826862471894239815080842233145810838878008566989321808186793676219943851128677407393400071452564901774511822066020530305947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11381884049494685619806927206200132659292283239320198059720324959629063438664680016475241980518368839486822515133765925817240165802843169803277793641192173908615326525263183871 rfl
  have hInt119 : (6790600601516521828420522427537216395661754764919989826862471894239815080842233145810838878008566989321808186793676219943851128677407393400071452564901774511822066020530305947 : Int) * 1099511627776 ≤ (544836606874 : Int) * 13703822809907336609144586088884654022698886997710799198198641200028940612446995863366208072678747452356929253410098414186613350101480410272606610919522304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2321938760412650989337658882684521363406603758390601138478316240399877173782315846890966092160378612870106738276332488369373184298637240469328817278330130091384673474736816128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) / q11EdgeS000G028082P07LogDown)) + ((q11EdgeS000G028082P07LogK : Rat) * L2.hi))) = N3.frac (544836606874) 1099511627776 := root129_rup_cert (544836606874 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G028082P07LogPositive.lo = N3.frac (68104575859) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G028082P07LogPositive.hi = N3.frac (272418303437) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544836606872 : Int) * 137438953472 = (68104575859 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogK : Rat) * L2.lo))) = q11EdgeS000G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544836606874 : Int) * 549755813888 = (272418303437 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G028082P07LogY * q11EdgeS000G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G028082P07LogY) * q11EdgeS000G028082P07LogP6) / ((1 : Rat) - (q11EdgeS000G028082P07LogY ^ 2))))) + ((q11EdgeS000G028082P07LogUp - q11EdgeS000G028082P07LogDown) / q11EdgeS000G028082P07LogDown)) + ((q11EdgeS000G028082P07LogK : Rat) * L2.hi))) = q11EdgeS000G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G028082P07LogValue : QI := ⟨((68104575859 : Rat) / 137438953472), ((272418303437 : Rat) / 549755813888)⟩
theorem q11EdgeS000G028082P07LogValue_exact : logI q11EdgeS000G028082P07LogArgument = q11EdgeS000G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G028082P07LogArgument q11EdgeS000G028082P07LogK q11EdgeS000G028082P07LogPositive q11EdgeS000G028082P07LogValue q11EdgeS000G028082P07LogK_exact q11EdgeS000G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07LogArgument = N3.frac (641769853306330812809364764610562963405049) (390998509590878394800399511783820219140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390998509590878394800399511783820219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390998509590878394800399511783820219140624 rfl
  have hInt7 : (0 : Int) * 390998509590878394800399511783820219140625 < (641769853306330812809364764610562963405049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641769853306330812809364764610562963405048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P07LogPositive.lo = N3.frac (68104575859) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G028082P07LogPositive.hi = N3.frac (272418303437) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G028082P07LogValue.lo = N3.frac (68104575859) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G028082P07LogValue.hi = N3.frac (272418303437) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68104575859 : Int) * 137438953472 = (68104575859 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G028082P07LogPositive.lo = q11EdgeS000G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272418303437 : Int) * 549755813888 = (272418303437 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G028082P07LogPositive.hi = q11EdgeS000G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G028082P07AtanMagnitude : Rat := ((800494051498279511243 : Rat) / 31291002256250000000)
def q11EdgeS000G028082P07AtanReduced : Rat := ((31291002256250000000 : Rat) / 800494051498279511243)
def q11EdgeS000G028082P07AtanRatio : Rat := ((31291002256250000000 : Rat) / 800494051498279511243)
def q11EdgeS000G028082P07AtanDown : Rat := ((21489741717 : Rat) / 549755813888)
def q11EdgeS000G028082P07AtanUp : Rat := ((42979483435 : Rat) / 1099511627776)
def q11EdgeS000G028082P07AtanIndex : Nat := 0
theorem q11EdgeS000G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G028082P07AtanArgument = q11EdgeS000G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G028082P07AtanArgument = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (31291002256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31291002256249999999 rfl
  have hInt5 : (0 : Int) * 31291002256250000000 ≤ (800494051498279511243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800494051498279511243 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G028082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G028082P07AtanMagnitude = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hInt8 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800494051498279511243 : Int) * 31291002256250000000 = (800494051498279511243 : Int) * 31291002256250000000 := rfl
  have hBridge11 : q11EdgeS000G028082P07AtanArgument = q11EdgeS000G028082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G028082P07AtanMagnitude = q11EdgeS000G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G028082P07AtanMagnitude = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (31291002256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31291002256249999999 rfl
  have hInt5 : (1 : Int) * 31291002256250000000 < (800494051498279511243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769203049242029511242 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (31291002256250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 31291002256250000000 * (800494051498279511243 : Int) = (31291002256250000000 : Int) * 1 * (800494051498279511243 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G028082P07AtanMagnitude) = N3.frac (31291002256250000000) (800494051498279511243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G028082P07AtanReduced = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hInt14 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (31291002256250000000 : Int) * 800494051498279511243 = (31291002256250000000 : Int) * 800494051498279511243 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G028082P07AtanMagnitude) = q11EdgeS000G028082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G028082P07AtanIndex_exact : atIdx q11EdgeS000G028082P07AtanReduced = q11EdgeS000G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G028082P07AtanReduced = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800494051498279511243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800494051498279511242 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (31291002256250000000 : Int) * 8 < (1 : Int) * 800494051498279511243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550166033448279511242 rfl
  have hBridge13 : q11EdgeS000G028082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G028082P07AtanIndex]
theorem q11EdgeS000G028082P07AtanRatio_exact : (q11EdgeS000G028082P07AtanReduced - (q11EdgeS000G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G028082P07AtanReduced * ((q11EdgeS000G028082P07AtanIndex : Rat) / 4)) = q11EdgeS000G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G028082P07AtanReduced = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G028082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G028082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G028082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((31291002256250000000 : Int) * 1 - (0 : Int) * 800494051498279511243) * (800494051498279511243 : Int) = (31291002256250000000 : Int) * 800494051498279511243 * 1 := rfl
  have hBridge16 : (q11EdgeS000G028082P07AtanReduced - ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (31291002256250000000) (800494051498279511243) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31291002256250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800494051498279511243 * 1 := rfl
  have hBridge22 : (q11EdgeS000G028082P07AtanReduced * ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G028082P07AtanReduced * ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (31291002256250000000 : Int) * 1 * (800494051498279511243 : Int) = (31291002256250000000 : Int) * 800494051498279511243 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P07AtanReduced - ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P07AtanReduced * ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (31291002256250000000) (800494051498279511243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G028082P07AtanRatio = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hInt35 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800494051498279511243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (31291002256250000000 : Int) * 800494051498279511243 = (31291002256250000000 : Int) * 800494051498279511243 := rfl
  have hBridge38 : ((q11EdgeS000G028082P07AtanReduced - ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G028082P07AtanReduced * ((q11EdgeS000G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G028082P07AtanDown_exact : rdn q11EdgeS000G028082P07AtanRatio = q11EdgeS000G028082P07AtanDown := by
  have hBridge1 : q11EdgeS000G028082P07AtanRatio = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hInt2 : 0 < (800494051498279511243 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42979483434 : Int) * 800494051498279511243 ≤ (31291002256250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126079036629864751538 rfl
  have hInt4 : (31291002256250000000 : Int) * 1099511627776 < ((42979483434 : Int)+1) * 800494051498279511243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674415014868414759704 rfl
  have hBridge5 : (rdn q11EdgeS000G028082P07AtanRatio) = N3.frac (42979483434) 1099511627776 := root129_rdn_cert (42979483434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42979483434 : Int) * 549755813888 = (21489741717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G028082P07AtanRatio) = q11EdgeS000G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G028082P07AtanUp_exact : rup q11EdgeS000G028082P07AtanRatio = q11EdgeS000G028082P07AtanUp := by
  have hBridge1 : q11EdgeS000G028082P07AtanRatio = N3.frac (31291002256250000000) (800494051498279511243) := rfl
  have hInt2 : 0 < (800494051498279511243 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42979483435 : Int)-1) * 800494051498279511243 < (31291002256250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126079036629864751537 rfl
  have hInt4 : (31291002256250000000 : Int) * 1099511627776 ≤ (42979483435 : Int) * 800494051498279511243 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674415014868414759705 rfl
  have hBridge5 : (rup q11EdgeS000G028082P07AtanRatio) = N3.frac (42979483435) 1099511627776 := root129_rup_cert (42979483435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G028082P07AtanUp = N3.frac (42979483435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42979483435 : Int) * 1099511627776 = (42979483435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G028082P07AtanRatio) = q11EdgeS000G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G028082P07AtanH0 : Rat := ((970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G028082P07AtanH1 : Rat := ((3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G028082P07AtanH2 : Rat := ((2123420540939863127595793632720825089552167778756429841203090996071161893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G028082P07AtanH3 : Rat := ((1003589742222641695166650749423618559013115662295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G028082P07AtanH4 : Rat := ((3320389722948659899469183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G028082P07AtanP1 : Rat := ((461808999063370108089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G028082P07AtanP2 : Rat := ((213267551615911773370221556421211543231921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G028082P07AtanP3 : Rat := ((98488874544439836330193589069860336991468649364020330165108969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G028082P07AtanP4 : Rat := ((45483048572245592456815647906771380129484707029963548670251287129968453581993350241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G028082P07AtanP5 : Rat := ((21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G028082P07AtanP6 : Rat := ((9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G028082P07AtanH6_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 6 0 = q11EdgeS000G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G028082P07AtanH5_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 5 1 = q11EdgeS000G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-461808999063370108089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH6)) = q11EdgeS000G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 5 0 q11EdgeS000G028082P07AtanH6 q11EdgeS000G028082P07AtanH5 q11EdgeS000G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24b89816e53a05d2 : q11EdgeS000G028082P07AtanH4 = N3.frac (3320389722948659899469183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanH4_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 4 2 = q11EdgeS000G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH4 = N3.frac (3320389722948659899469183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_24b89816e53a05d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461808999063370108089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-461808999063370108089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH5) = N3.frac (-461808999063370108089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-461808999063370108089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320389722948659899469183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH5)) = N3.frac (3320389722948659899469183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320389722948659899469183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320389722948659899469183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH5)) = q11EdgeS000G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 4 1 q11EdgeS000G028082P07AtanH5 q11EdgeS000G028082P07AtanH4 q11EdgeS000G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0222f51829e9f8c : q11EdgeS000G028082P07AtanH3 = N3.frac (1003589742222641695166650749423618559013115662295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanH3_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 3 3 = q11EdgeS000G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH3 = N3.frac (1003589742222641695166650749423618559013115662295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0222f51829e9f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH4 = N3.frac (3320389722948659899469183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_24b89816e53a05d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461808999063370108089 : Int) * (3320389722948659899469183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-170376206050580156911796152689431000048280143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH4) = N3.frac (-170376206050580156911796152689431000048280143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-170376206050580156911796152689431000048280143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003589742222641695166650749423618559013115662295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH4)) = N3.frac (1003589742222641695166650749423618559013115662295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003589742222641695166650749423618559013115662295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003589742222641695166650749423618559013115662295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH4)) = q11EdgeS000G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 3 2 q11EdgeS000G028082P07AtanH4 q11EdgeS000G028082P07AtanH3 q11EdgeS000G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78f3025b9d3ff632 : q11EdgeS000G028082P07AtanH2 = N3.frac (2123420540939863127595793632720825089552167778756429841203090996071161893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanH2_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 2 4 = q11EdgeS000G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH2 = N3.frac (2123420540939863127595793632720825089552167778756429841203090996071161893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78f3025b9d3ff632
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH3 = N3.frac (1003589742222641695166650749423618559013115662295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0222f51829e9f8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-461808999063370108089 : Int) * (1003589742222641695166650749423618559013115662295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-463466774326103786822234572099749960554756934409843557393292971804255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH3) = N3.frac (-463466774326103786822234572099749960554756934409843557393292971804255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-463466774326103786822234572099749960554756934409843557393292971804255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123420540939863127595793632720825089552167778756429841203090996071161893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH3)) = N3.frac (2123420540939863127595793632720825089552167778756429841203090996071161893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123420540939863127595793632720825089552167778756429841203090996071161893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123420540939863127595793632720825089552167778756429841203090996071161893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH3)) = q11EdgeS000G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 2 3 q11EdgeS000G028082P07AtanH3 q11EdgeS000G028082P07AtanH2 q11EdgeS000G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4674c53855dc64d3 : q11EdgeS000G028082P07AtanH1 = N3.frac (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanH1_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 1 5 = q11EdgeS000G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH1 = N3.frac (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4674c53855dc64d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH2 = N3.frac (2123420540939863127595793632720825089552167778756429841203090996071161893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78f3025b9d3ff632
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-461808999063370108089 : Int) * (2123420540939863127595793632720825089552167778756429841203090996071161893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-980614714602038099349784710181988922267428613273744306523786405642321188795207310495227852477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH2) = N3.frac (-980614714602038099349784710181988922267428613273744306523786405642321188795207310495227852477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-980614714602038099349784710181988922267428613273744306523786405642321188795207310495227852477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH2)) = N3.frac (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH2)) = q11EdgeS000G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 1 4 q11EdgeS000G028082P07AtanH2 q11EdgeS000G028082P07AtanH1 q11EdgeS000G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ce806436d36fb9b : q11EdgeS000G028082P07AtanH0 = N3.frac (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanH0_exact : hsum (-q11EdgeS000G028082P07AtanDown ^ 2) 0 6 = q11EdgeS000G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge8 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (-461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G028082P07AtanH0 = N3.frac (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ce806436d36fb9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G028082P07AtanH1 = N3.frac (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4674c53855dc64d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-461808999063370108089 : Int) * (3209382409096625064303838758663507018084921312235613596883596683796958170908405830251484642499529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-494040559318833275129284918721945863841802144371048902888344618644581455851792337124693151266098237769796558620530027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH1) = N3.frac (-494040559318833275129284918721945863841802144371048902888344618644581455851792337124693151266098237769796558620530027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-494040559318833275129284918721945863841802144371048902888344618644581455851792337124693151266098237769796558620530027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH1)) = N3.frac (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G028082P07AtanDown ^ 2)) * q11EdgeS000G028082P07AtanH1)) = q11EdgeS000G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G028082P07AtanDown ^ 2) 0 5 q11EdgeS000G028082P07AtanH1 q11EdgeS000G028082P07AtanH0 q11EdgeS000G028082P07AtanH1_exact hBridge33
theorem q11EdgeS000G028082P07AtanP0_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a86b153b0f8dcde : q11EdgeS000G028082P07AtanP1 = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP1_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP1 = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a86b153b0f8dcde
  have hBridge2 : q11EdgeS000G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP0 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461808999063370108089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (461808999063370108089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP0 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 0 q11EdgeS000G028082P07AtanP0 q11EdgeS000G028082P07AtanP1 q11EdgeS000G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_764cc868fbc2bfd7 : q11EdgeS000G028082P07AtanP2 = N3.frac (213267551615911773370221556421211543231921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP2_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP2 = N3.frac (213267551615911773370221556421211543231921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_764cc868fbc2bfd7
  have hBridge2 : q11EdgeS000G028082P07AtanP1 = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a86b153b0f8dcde
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461808999063370108089 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (213267551615911773370221556421211543231921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP1 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (213267551615911773370221556421211543231921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213267551615911773370221556421211543231921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (213267551615911773370221556421211543231921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP1 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 1 q11EdgeS000G028082P07AtanP1 q11EdgeS000G028082P07AtanP2 q11EdgeS000G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55502e9ecfc7e55d : q11EdgeS000G028082P07AtanP3 = N3.frac (98488874544439836330193589069860336991468649364020330165108969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP3_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP3 = N3.frac (98488874544439836330193589069860336991468649364020330165108969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55502e9ecfc7e55d
  have hBridge2 : q11EdgeS000G028082P07AtanP2 = N3.frac (213267551615911773370221556421211543231921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_764cc868fbc2bfd7
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213267551615911773370221556421211543231921 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (98488874544439836330193589069860336991468649364020330165108969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP2 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (98488874544439836330193589069860336991468649364020330165108969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98488874544439836330193589069860336991468649364020330165108969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (98488874544439836330193589069860336991468649364020330165108969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP2 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 2 q11EdgeS000G028082P07AtanP2 q11EdgeS000G028082P07AtanP3 q11EdgeS000G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c981923afc40a04 : q11EdgeS000G028082P07AtanP4 = N3.frac (45483048572245592456815647906771380129484707029963548670251287129968453581993350241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP4_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP4 = N3.frac (45483048572245592456815647906771380129484707029963548670251287129968453581993350241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c981923afc40a04
  have hBridge2 : q11EdgeS000G028082P07AtanP3 = N3.frac (98488874544439836330193589069860336991468649364020330165108969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55502e9ecfc7e55d
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98488874544439836330193589069860336991468649364020330165108969 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (45483048572245592456815647906771380129484707029963548670251287129968453581993350241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP3 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (45483048572245592456815647906771380129484707029963548670251287129968453581993350241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45483048572245592456815647906771380129484707029963548670251287129968453581993350241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (45483048572245592456815647906771380129484707029963548670251287129968453581993350241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP3 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 3 q11EdgeS000G028082P07AtanP3 q11EdgeS000G028082P07AtanP4 q11EdgeS000G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3be4b22f9e415f75 : q11EdgeS000G028082P07AtanP5 = N3.frac (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP5_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP5 = N3.frac (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3be4b22f9e415f75
  have hBridge2 : q11EdgeS000G028082P07AtanP4 = N3.frac (45483048572245592456815647906771380129484707029963548670251287129968453581993350241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7c981923afc40a04
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45483048572245592456815647906771380129484707029963548670251287129968453581993350241 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP4 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP4 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 4 q11EdgeS000G028082P07AtanP4 q11EdgeS000G028082P07AtanP5 q11EdgeS000G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_575962cfad838297 : q11EdgeS000G028082P07AtanP6 = N3.frac (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanP6_exact : (q11EdgeS000G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G028082P07AtanP6 = N3.frac (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_575962cfad838297
  have hBridge2 : q11EdgeS000G028082P07AtanP5 = N3.frac (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3be4b22f9e415f75
  have hBridge3 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21489741717 : Int) * (21489741717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461808999063370108089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G028082P07AtanDown ^ 2) = (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanDown) := pow_two q11EdgeS000G028082P07AtanDown
  have hBridge10 : (q11EdgeS000G028082P07AtanDown ^ 2) = N3.frac (461808999063370108089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21004481135499381938884425406804787052044491893132882118257816228916150734495788994103716587851404199449 : Int) * (461808999063370108089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G028082P07AtanP5 * (q11EdgeS000G028082P07AtanDown ^ 2)) = N3.frac (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G028082P07AtanP5 * (q11EdgeS000G028082P07AtanDown ^ 2)) = q11EdgeS000G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G028082P07AtanDown ^ 2) 5 q11EdgeS000G028082P07AtanP5 q11EdgeS000G028082P07AtanP6 q11EdgeS000G028082P07AtanP5_exact hBridge19
def q11EdgeS000G028082P07AtanSeries : QI := ⟨((81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Rat) / (5005 * 2 ^ 507)), ((81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G028082P07AtanShifted : QI := ⟨((81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Rat) / (5005 * 2 ^ 507)), ((81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G028082P07AtanPositive : QI := ⟨((61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G028082P07AtanValue : QI := ⟨((421037803387 : Rat) / 274877906944), ((842075606775 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b37a698c30feb448 : q11EdgeS000G028082P07AtanSeries.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d329c9ebe90fb951 : q11EdgeS000G028082P07AtanSeries.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanSeries_exact : atser q11EdgeS000G028082P07AtanRatio = q11EdgeS000G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G028082P07AtanRatio q11EdgeS000G028082P07AtanDown q11EdgeS000G028082P07AtanUp q11EdgeS000G028082P07AtanH0 q11EdgeS000G028082P07AtanP6 q11EdgeS000G028082P07AtanSeries
    q11EdgeS000G028082P07AtanDown_exact q11EdgeS000G028082P07AtanUp_exact q11EdgeS000G028082P07AtanH0_exact q11EdgeS000G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07AtanDown = N3.frac (21489741717) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G028082P07AtanUp = N3.frac (42979483435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G028082P07AtanH0 = N3.frac (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9ce806436d36fb9b
  have hBridge7 : q11EdgeS000G028082P07AtanP6 = N3.frac (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_575962cfad838297
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21489741717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21489741717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G028082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21489741717 : Int) * (970371392119841134515426263148816698293322973479897556995357604861970002993839477128122827369098223151705517122539416213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (20853030586221115091808764347226545980500225405745439191449521496535478800139327105641688477213699442733781271007293093569332257721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) = N3.frac (20853030586221115091808764347226545980500225405745439191449521496535478800139327105641688477213699442733781271007293093569332257721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21489741717 : Int) * (9700058409030409178224852962266486927020704856241998384722556713275815520426129924445069149087041637940704789940511644242961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) = N3.frac (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat)) = N3.frac (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((20853030586221115091808764347226545980500225405745439191449521496535478800139327105641688477213699442733781271007293093569332257721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) - ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat))) = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((20853030586221115091808764347226545980500225405745439191449521496535478800139327105641688477213699442733781271007293093569332257721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (208451749849877433638878310709409150986631975671928160535618942472181700516497469854209260568085491150970373696766335029612221885304037 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (81931743051912951214821099041062653299776030100418626057362994285918934973372589280629630366467979170881197179459714089047250561299221947574303344709805157 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) + ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat))) = N3.frac (81931743051912951214821099041062653299776030100418626057362994285918934973372589280629630366467979170881197179459714089047250561299221947574303344709805157) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42979483435 : Int) * 549755813888 - (21489741717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G028082P07AtanUp - q11EdgeS000G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((81931743051912951214821099041062653299776030100418626057362994285918934973372589280629630366467979170881197179459714089047250561299221947574303344709805157 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) + ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P07AtanUp - q11EdgeS000G028082P07AtanDown)) = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G028082P07AtanSeries.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b37a698c30feb448
  have hBridge52 : q11EdgeS000G028082P07AtanSeries.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d329c9ebe90fb951
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) - ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat))) = q11EdgeS000G028082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanH0) + ((q11EdgeS000G028082P07AtanDown * q11EdgeS000G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G028082P07AtanUp - q11EdgeS000G028082P07AtanDown)) = q11EdgeS000G028082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80737674c9e9a413 : q11EdgeS000G028082P07AtanShifted.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc65cd50dd7edcb4 : q11EdgeS000G028082P07AtanShifted.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanShifted_exact : atanS q11EdgeS000G028082P07AtanReduced = q11EdgeS000G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G028082P07AtanReduced q11EdgeS000G028082P07AtanRatio q11EdgeS000G028082P07AtanIndex q11EdgeS000G028082P07AtanSeries q11EdgeS000G028082P07AtanShifted
    q11EdgeS000G028082P07AtanIndex_exact q11EdgeS000G028082P07AtanRatio_exact q11EdgeS000G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07AtanSeries.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b37a698c30feb448
  have hBridge5 : q11EdgeS000G028082P07AtanSeries.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d329c9ebe90fb951
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G028082P07AtanSeries.lo) = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G028082P07AtanSeries.hi) = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G028082P07AtanShifted.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80737674c9e9a413
  have hBridge17 : q11EdgeS000G028082P07AtanShifted.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc65cd50dd7edcb4
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G028082P07AtanSeries.lo) = q11EdgeS000G028082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G028082P07AtanSeries.hi) = q11EdgeS000G028082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G028082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_625628253fbc2e0c : q11EdgeS000G028082P07AtanPositive.lo = N3.frac (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3a555e3077725a3 : q11EdgeS000G028082P07AtanPositive.hi = N3.frac (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G028082P07AtanPositive_exact : atanP q11EdgeS000G028082P07AtanMagnitude = q11EdgeS000G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G028082P07AtanMagnitude q11EdgeS000G028082P07AtanReduced q11EdgeS000G028082P07AtanShifted q11EdgeS000G028082P07AtanPositive
    q11EdgeS000G028082P07AtanReduced_exact q11EdgeS000G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07AtanMagnitude = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31291002256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31291002256249999999 rfl
  have hInt7 : (1 : Int) * 31291002256250000000 < (800494051498279511243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769203049242029511242 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G028082P07AtanShifted.lo = N3.frac (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80737674c9e9a413
  have hBridge24 : q11EdgeS000G028082P07AtanShifted.hi = N3.frac (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc65cd50dd7edcb4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (81931743053820220684343992243951434322128910637561171675531717504919188950780424431117048204444313649132268629124622998991420501190788978613712264138269797 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P07AtanShifted.hi) = N3.frac (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (81931743051912951054313251656657029397839730854173579797656373018534251360946003577049720968764927383140066542033885902800062814789143974772892493025696667 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P07AtanShifted.lo) = N3.frac (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G028082P07AtanPositive.lo = N3.frac (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625628253fbc2e0c
  have hBridge46 : q11EdgeS000G028082P07AtanPositive.hi = N3.frac (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a555e3077725a3
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G028082P07AtanShifted.hi) = q11EdgeS000G028082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G028082P07AtanShifted.lo) = q11EdgeS000G028082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G028082P07AtanValue_exact : atanI q11EdgeS000G028082P07AtanArgument = q11EdgeS000G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G028082P07AtanArgument q11EdgeS000G028082P07AtanMagnitude q11EdgeS000G028082P07AtanPositive q11EdgeS000G028082P07AtanValue
    q11EdgeS000G028082P07AtanMagnitude_exact q11EdgeS000G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07AtanArgument = N3.frac (800494051498279511243) (31291002256250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31291002256250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31291002256249999999 rfl
  have hInt7 : (0 : Int) * 31291002256250000000 ≤ (800494051498279511243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800494051498279511243 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G028082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G028082P07AtanPositive.lo = N3.frac (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_625628253fbc2e0c
  have hBridge10 : q11EdgeS000G028082P07AtanPositive.hi = N3.frac (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a555e3077725a3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1684151213548 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11131194151700432081414963964223594168483178799551810114340719508325973014346169940876397818933783303793057239102497623040891816201194731022793457383091749133473697234944 rfl
  have hInt13 : (61266521294795256899105292242838853446050249324575668862695854866444645472207375198913070210808344919545398117945205590680801839357460830081451029788934284487111191764719 : Int) * 1099511627776 < ((1684151213548 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28867145673788313180831165021670287073812459482785932247387486783961990000803722996601060218398126624283573263969861154793904006582390210949641309669708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G028082P07AtanPositive.lo) = N3.frac (1684151213548) 1099511627776 := root129_rdn_cert (1684151213548 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1684151213550 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11131197737687162309728884126458978933271278871488963689914318453725817153317630723587621108172489698849273868581875839223837069010529954940031872192263023354471207927807 rfl
  have hInt17 : (61266521294831635180517723299481525537769217315837451651587755735590421891341654445517090577712085607873078569277852404881719615713186031178892597920960064612317603881233 : Int) * 1099511627776 ≤ (1684151213550 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28867142087801582952517244859434902309024359410848778671813887838562145861832262213889836929159420229227356634490482938610958753773054987032402894860536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G028082P07AtanPositive.hi) = N3.frac (1684151213550) 1099511627776 := root129_rup_cert (1684151213550 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G028082P07AtanValue.lo = N3.frac (421037803387) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G028082P07AtanValue.hi = N3.frac (842075606775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684151213548 : Int) * 274877906944 = (421037803387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G028082P07AtanPositive.lo) = q11EdgeS000G028082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684151213550 : Int) * 549755813888 = (842075606775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G028082P07AtanPositive.hi) = q11EdgeS000G028082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G028082P07 : EV := ⟨⟨((-974549397577 : Rat) / 1099511627776), ((-974549397575 : Rat) / 1099511627776)⟩, ⟨((68104575859 : Rat) / 274877906944), ((272418303437 : Rat) / 1099511627776)⟩, ⟨((421037803387 : Rat) / 274877906944), ((842075606775 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G028082P07AtU_exact : edge q11EdgeS000G028082P07U q11EdgeS000G028082Y = q11EdgeS000G028082P07 := by
  refine q11Edge082_exact q11EdgeS000G028082P07U q11EdgeS000G028082Y q11EdgeS000G028082P07LogArgument q11EdgeS000G028082P07AtanArgument q11EdgeS000G028082P07LogValue q11EdgeS000G028082P07AtanValue q11EdgeS000G028082P07
    q11EdgeS000G028082P07LogArgument_exact q11EdgeS000G028082P07AtanArgument_exact q11EdgeS000G028082P07LogValue_exact q11EdgeS000G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G028082P07U = N3.frac (800494051498279511243) (625298736278011675625) := rfl
  have hBridge5 : q11EdgeS000G028082Y = N3.frac (50065603610000000) (1000477978044818681) := rfl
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
  have hInt17 : 0 < (625298736278011675625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625298736278011675624 rfl
  have hInt18 : (0 : Int) * 625298736278011675625 ≤ (800494051498279511243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800494051498279511243 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G028082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000477978044818681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000477978044818680 rfl
  have hInt22 : (0 : Int) * 1000477978044818681 ≤ (50065603610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50065603610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G028082P07LogValue.lo = N3.frac (68104575859) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G028082P07LogValue.hi = N3.frac (272418303437) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (68104575859 : Int) * (274877906944 : Int) = (68104575859 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) = N3.frac (68104575859) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272418303437 : Int) * (1099511627776 : Int) = (272418303437 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) = N3.frac (272418303437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G028082P07AtanValue.lo = N3.frac (421037803387) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G028082P07AtanValue.hi = N3.frac (842075606775) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((68104575859 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206773331085 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-206773331085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34376161568565618057158852608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800494051498279511243 : Int) * (-206773331085 : Int) * (34376161568565618057158852608000 : Int) = (-33104164308405357937224163777731 : Int) * 625298736278011675625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (-33104164308405357937224163777731) (34376161568565618057158852608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (50065603610000000 : Int) * (421037803387 : Int) * (2148510098035351128572428288 : Int) = (164683685696864511148984375 : Int) * 1000477978044818681 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.lo) = N3.frac (164683685696864511148984375) (2148510098035351128572428288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34376161568565618057158852608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148510098035351128572428288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34376161568565618057158852608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33104164308405357937224163777731 : Int) * 2148510098035351128572428288 + (164683685696864511148984375 : Int) * 34376161568565618057158852608000) * (34376161568565618057158852608000 : Int) = (-30469225337255525758840413777731 : Int) * 34376161568565618057158852608000 * 2148510098035351128572428288 := rfl
  have hBridge57 : ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.lo)) = N3.frac (-30469225337255525758840413777731) (34376161568565618057158852608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272418303437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827093324339 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827093324339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625298736278011675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800494051498279511243 : Int) * (-827093324339 : Int) * (687523231371312361143177052160000 : Int) = (-662083286167306664692984996043377 : Int) * 625298736278011675625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (-662083286167306664692984996043377) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000477978044818681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (50065603610000000 : Int) * (842075606775 : Int) * (4297020196070702257144856576 : Int) = (329367371394120159826171875 : Int) * 1000477978044818681 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.hi) = N3.frac (329367371394120159826171875) (4297020196070702257144856576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297020196070702257144856576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687523231371312361143177052160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-662083286167306664692984996043377 : Int) * 4297020196070702257144856576 + (329367371394120159826171875 : Int) * 687523231371312361143177052160000) * (687523231371312361143177052160000 : Int) = (-609384506744247439120797496043377 : Int) * 687523231371312361143177052160000 * 4297020196070702257144856576 := rfl
  have hBridge77 : ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.hi)) = N3.frac (-609384506744247439120797496043377) (687523231371312361143177052160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34376161568565618057158852608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-974549397577 : Int) * 34376161568565618057158852608000 ≤ (-30469225337255525758840413777731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15676754045511986352546060959744 rfl
  have hInt80 : (-30469225337255525758840413777731 : Int) * 1099511627776 < ((-974549397577 : Int)+1) * 34376161568565618057158852608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18699407523053631704612791648255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.lo))) = N3.frac (-974549397577) 1099511627776 := root129_rdn_cert (-974549397577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687523231371312361143177052160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-974549397575 : Int)-1) * 687523231371312361143177052160000 < (-609384506744247439120797496043377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574974008777829695317164790120447 rfl
  have hInt84 : (-609384506744247439120797496043377 : Int) * 1099511627776 ≤ (-974549397575 : Int) * 687523231371312361143177052160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112549222593482665826012262039552 rfl
  have hBridge85 : (rup ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.hi))) = N3.frac (-974549397575) 1099511627776 := root129_rup_cert (-974549397575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G028082P07.g.lo = N3.frac (-974549397577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-974549397577 : Int) * 1099511627776 = (-974549397577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.lo))) = q11EdgeS000G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G028082P07.g.hi = N3.frac (-974549397575) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-974549397575 : Int) * 1099511627776 = (-974549397575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G028082Y * q11EdgeS000G028082P07AtanValue.hi))) = q11EdgeS000G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G028082P07.l.lo = N3.frac (68104575859) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (68104575859 : Int) * 274877906944 = (68104575859 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.lo) = q11EdgeS000G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G028082P07.l.hi = N3.frac (272418303437) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272418303437 : Int) * 1099511627776 = (272418303437 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G028082P07LogValue.hi) = q11EdgeS000G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G028082P07.a.lo = N3.frac (421037803387) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421037803387 : Int) * 274877906944 = (421037803387 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G028082P07AtanValue.lo = q11EdgeS000G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G028082P07.a.hi = N3.frac (842075606775) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842075606775 : Int) * 549755813888 = (842075606775 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G028082P07AtanValue.hi = q11EdgeS000G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G028082P07_exact : edge (q11EdgeS000G028082X - pinnedEdge 7) q11EdgeS000G028082Y = q11EdgeS000G028082P07 := by
  rw [q11EdgeS000G028082P07U_exact]
  exact q11EdgeS000G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
