/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082P05U : Rat := ((38284694678904526133 : Rat) / 25000297816129022500)
def q11EdgeS000G004082P05LogArgument : Rat := ((1465756891095995709651422207873279933689 : Rat) / 625014890895145571705946366805506250000)
def q11EdgeS000G004082P05AtanArgument : Rat := ((38284694678904526133 : Rat) / 197596657500000000)
theorem q11EdgeS000G004082P05U_exact : q11EdgeS000G004082X - pinnedEdge 5 = q11EdgeS000G004082P05U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (28 : Int) * 50000595632258045000) * (25000297816129022500 : Int) = (38284694678904526133 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 5) = N3.frac (38284694678904526133) (25000297816129022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P05U = N3.frac (38284694678904526133) (25000297816129022500) := rfl
  have hInt9 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38284694678904526133 : Int) * 25000297816129022500 = (38284694678904526133 : Int) * 25000297816129022500 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 5) = q11EdgeS000G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P05LogArgument_exact : q11EdgeS000G004082P05U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P05LogArgument := by
  have hBridge1 : q11EdgeS000G004082P05U = N3.frac (38284694678904526133) (25000297816129022500) := rfl
  have hInt2 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38284694678904526133 : Int) * (38284694678904526133 : Int) * (625014890895145571705946366805506250000 : Int) = (1465717846656940537345172207873279933689 : Int) * 25000297816129022500 * 25000297816129022500 := rfl
  have hBridge6 : (q11EdgeS000G004082P05U * q11EdgeS000G004082P05U) = N3.frac (1465717846656940537345172207873279933689) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05U ^ 2) = (q11EdgeS000G004082P05U * q11EdgeS000G004082P05U) := pow_two q11EdgeS000G004082P05U
  have hBridge8 : (q11EdgeS000G004082P05U ^ 2) = N3.frac (1465717846656940537345172207873279933689) (625014890895145571705946366805506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1465717846656940537345172207873279933689 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 625014890895145571705946366805506250000) * (625014890895145571705946366805506250000 : Int) = (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P05U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P05LogArgument = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := rfl
  have hInt23 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 = (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 := rfl
  have hBridge26 : ((q11EdgeS000G004082P05U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P05AtanArgument_exact : q11EdgeS000G004082P05U / q11EdgeS000G004082Y = q11EdgeS000G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P05U = N3.frac (38284694678904526133) (25000297816129022500) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38284694678904526133 : Int) * 10000119126451609 * (197596657500000000 : Int) = (38284694678904526133 : Int) * 25000297816129022500 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P05U / q11EdgeS000G004082Y) = N3.frac (38284694678904526133) (197596657500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P05AtanArgument = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hInt10 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38284694678904526133 : Int) * 197596657500000000 = (38284694678904526133 : Int) * 197596657500000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P05U / q11EdgeS000G004082Y) = q11EdgeS000G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P05LogK : Int := 1
def q11EdgeS000G004082P05LogDown : Rat := ((1289262678961 : Rat) / 1099511627776)
def q11EdgeS000G004082P05LogUp : Rat := ((644631339481 : Rat) / 549755813888)
def q11EdgeS000G004082P05LogY : Rat := ((189751051185 : Rat) / 2388774306737)
theorem q11EdgeS000G004082P05LogK_exact : logRed q11EdgeS000G004082P05LogArgument = q11EdgeS000G004082P05LogK := by
  have hBridge1 : q11EdgeS000G004082P05LogArgument = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := rfl
  have hInt2 : (625014890895145571705946366805506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (89194661968356677957220453459064281209 : Int) * 1465756891095995709651422207873279933689 + (-209175320994119623672291623809924270635 : Int) * 625014890895145571705946366805506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P05LogArgument.num = (1465756891095995709651422207873279933689 : Int) ∧ q11EdgeS000G004082P05LogArgument.den = (625014890895145571705946366805506250000 : Nat) := N3.canonical hInt2 (89194661968356677957220453459064281209) (-209175320994119623672291623809924270635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1465756891095995709651422207873279933689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1465756891095995709651422207873279933689 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1465756891095995709651422207873279933689 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625014890895145571705946366805506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625014890895145571705946366805506250000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625014890895145571705946366805506250000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2500059563580582286823785467222025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465756891095995709651422207873279933689 : Int) * 1 * (2500059563580582286823785467222025000000 : Int) = (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P05LogArgument / pow2z (2 : Int)) = N3.frac (1465756891095995709651422207873279933689) (2500059563580582286823785467222025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1465756891095995709651422207873279933689 : Int) * 3 ≤ (4 : Int) * 2500059563580582286823785467222025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5602967581034342018340875245268260198933 rfl
  have hBridge42 : (q11EdgeS000G004082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2500059563580582286823785467222025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500059563580582286823785467222024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1465756891095995709651422207873279933689 : Int) * 3 < (2 : Int) * 2500059563580582286823785467222025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602848453873177444693304310824210198932 rfl
  have hBridge46 : (q11EdgeS000G004082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1465756891095995709651422207873279933689 : Int) - (Nat.log2 625014890895145571705946366805506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G004082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G004082P05LogDown_exact : rdn (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK) = q11EdgeS000G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogArgument = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := rfl
  have hInt10 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250029781790291143411892733611012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1465756891095995709651422207873279933689 : Int) * 1 * (1250029781790291143411892733611012500000 : Int) = (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK) = N3.frac (1465756891095995709651422207873279933689) (1250029781790291143411892733611012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250029781790291143411892733611012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289262678961 : Int) * 1250029781790291143411892733611012500000 ≤ (1465756891095995709651422207873279933689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 862389138978833729282359984851718045664 rfl
  have hInt18 : (1465756891095995709651422207873279933689 : Int) * 1099511627776 < ((1289262678961 : Int)+1) * 1250029781790291143411892733611012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387640642811457414129532748759294454335 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK)) = N3.frac (1289262678961) 1099511627776 := root129_rdn_cert (1289262678961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P05LogDown = N3.frac (1289262678961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289262678961 : Int) * 1099511627776 = (1289262678961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK)) = q11EdgeS000G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P05LogUp_exact : rup (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK) = q11EdgeS000G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogArgument = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := rfl
  have hInt10 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1250029781790291143411892733611012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1465756891095995709651422207873279933689 : Int) * 1 * (1250029781790291143411892733611012500000 : Int) = (1465756891095995709651422207873279933689 : Int) * 625014890895145571705946366805506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK) = N3.frac (1465756891095995709651422207873279933689) (1250029781790291143411892733611012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1250029781790291143411892733611012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289262678962 : Int)-1) * 1250029781790291143411892733611012500000 < (1465756891095995709651422207873279933689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862389138978833729282359984851718045663 rfl
  have hInt18 : (1465756891095995709651422207873279933689 : Int) * 1099511627776 ≤ (1289262678962 : Int) * 1250029781790291143411892733611012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387640642811457414129532748759294454336 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK)) = N3.frac (1289262678962) 1099511627776 := root129_rup_cert (1289262678962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P05LogUp = N3.frac (644631339481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289262678962 : Int) * 549755813888 = (644631339481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P05LogArgument / pow2z q11EdgeS000G004082P05LogK)) = q11EdgeS000G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P05LogY_exact : logCoordinate q11EdgeS000G004082P05LogDown = q11EdgeS000G004082P05LogY := by
  have hBridge1 : q11EdgeS000G004082P05LogDown = N3.frac (1289262678961) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289262678961 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189751051185 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P05LogDown - (1 : Rat)) = N3.frac (189751051185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289262678961 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388774306737 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P05LogDown + (1 : Rat)) = N3.frac (2388774306737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189751051185 : Int) * 1099511627776 * (2388774306737 : Int) = (189751051185 : Int) * 1099511627776 * (2388774306737 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P05LogDown - (1 : Rat)) / (q11EdgeS000G004082P05LogDown + (1 : Rat))) = N3.frac (189751051185) (2388774306737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P05LogDown = ((q11EdgeS000G004082P05LogDown - (1 : Rat)) / (q11EdgeS000G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P05LogDown = N3.frac (189751051185) (2388774306737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt23 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189751051185 : Int) * 2388774306737 = (189751051185 : Int) * 2388774306737 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P05LogDown = q11EdgeS000G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P05LogH0 : Rat := ((66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164 : Rat) / 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339)
def q11EdgeS000G004082P05LogH1 : Rat := ((11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771 : Rat) / 34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793)
def q11EdgeS000G004082P05LogH2 : Rat := ((2053080563880989310891793263976383867019206162177923074773762191558394533024 : Rat) / 10219117782545768480669421771706696895938840801836757532618414230018201129495)
def q11EdgeS000G004082P05LogH3 : Rat := ((51420017993154901113373961564157430052702879937553 : Rat) / 358173261824025578279597751718582814547366875780171)
def q11EdgeS000G004082P05LogH4 : Rat := ((63092718726627497008596884 : Rat) / 564918026164156661395129731)
def q11EdgeS000G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P05LogP1 : Rat := ((36005461425812489904225 : Rat) / 5706242688526834963587169)
def q11EdgeS000G004082P05LogP2 : Rat := ((1296393252485671178435210503885717549672850625 : Rat) / 32561205620365961661781613792598437686124261434561)
def q11EdgeS000G004082P05LogP3 : Rat := ((46677237245056425409933282878363682910861165190503736709388981390625 : Rat) / 185802141500832154193989486758303579926160741851577409683971167818512747809)
def q11EdgeS000G004082P05LogP4 : Rat := ((1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625 : Rat) / 1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721)
def q11EdgeS000G004082P05LogP5 : Rat := ((60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625 : Rat) / 6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849)
def q11EdgeS000G004082P05LogP6 : Rat := ((2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625 : Rat) / 34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481)
theorem q11EdgeS000G004082P05LogH6_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 6 0 = q11EdgeS000G004082P05LogH6 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P05LogH5_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 5 1 = q11EdgeS000G004082P05LogH5 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706242688526834963587169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH6)) = q11EdgeS000G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 5 0 q11EdgeS000G004082P05LogH6 q11EdgeS000G004082P05LogH5 q11EdgeS000G004082P05LogH6_exact hBridge32
theorem q11EdgeS000G004082P05LogH4_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 4 2 = q11EdgeS000G004082P05LogH4 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH4 = N3.frac (63092718726627497008596884) (564918026164156661395129731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62768669573795184599458859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (1 : Int) * (62768669573795184599458859 : Int) = (36005461425812489904225 : Int) * 5706242688526834963587169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH5) = N3.frac (36005461425812489904225) (62768669573795184599458859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62768669573795184599458859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564918026164156661395129731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62768669573795184599458859 + (36005461425812489904225 : Int) * 9) * (564918026164156661395129731 : Int) = (63092718726627497008596884 : Int) * 9 * 62768669573795184599458859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH5)) = N3.frac (63092718726627497008596884) (564918026164156661395129731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564918026164156661395129731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564918026164156661395129731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63092718726627497008596884 : Int) * 564918026164156661395129731 = (63092718726627497008596884 : Int) * 564918026164156661395129731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH5)) = q11EdgeS000G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 4 1 q11EdgeS000G004082P05LogH5 q11EdgeS000G004082P05LogH4 q11EdgeS000G004082P05LogH5_exact hBridge32
theorem q11EdgeS000G004082P05LogH3_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 3 3 = q11EdgeS000G004082P05LogH3 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH3 = N3.frac (51420017993154901113373961564157430052702879937553) (358173261824025578279597751718582814547366875780171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH4 = N3.frac (63092718726627497008596884) (564918026164156661395129731) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564918026164156661395129731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (63092718726627497008596884 : Int) * (358173261824025578279597751718582814547366875780171 : Int) = (252409161151247073431425604359885117364754826100 : Int) * 5706242688526834963587169 * 564918026164156661395129731 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH4) = N3.frac (252409161151247073431425604359885117364754826100) (358173261824025578279597751718582814547366875780171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358173261824025578279597751718582814547366875780171 + (252409161151247073431425604359885117364754826100 : Int) * 7) * (358173261824025578279597751718582814547366875780171 : Int) = (51420017993154901113373961564157430052702879937553 : Int) * 7 * 358173261824025578279597751718582814547366875780171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH4)) = N3.frac (51420017993154901113373961564157430052702879937553) (358173261824025578279597751718582814547366875780171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51420017993154901113373961564157430052702879937553 : Int) * 358173261824025578279597751718582814547366875780171 = (51420017993154901113373961564157430052702879937553 : Int) * 358173261824025578279597751718582814547366875780171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH4)) = q11EdgeS000G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 3 2 q11EdgeS000G004082P05LogH4 q11EdgeS000G004082P05LogH3 q11EdgeS000G004082P05LogH4_exact hBridge32
theorem q11EdgeS000G004082P05LogH2_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 2 4 = q11EdgeS000G004082P05LogH2 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH2 = N3.frac (2053080563880989310891793263976383867019206162177923074773762191558394533024) (10219117782545768480669421771706696895938840801836757532618414230018201129495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH3 = N3.frac (51420017993154901113373961564157430052702879937553) (358173261824025578279597751718582814547366875780171) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358173261824025578279597751718582814547366875780171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2043823556509153696133884354341339379187768160367351506523682846003640225899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (51420017993154901113373961564157430052702879937553 : Int) * (2043823556509153696133884354341339379187768160367351506523682846003640225899 : Int) = (1851401474367122951581781927008897566287600362114313650015869110950861425 : Int) * 5706242688526834963587169 * 358173261824025578279597751718582814547366875780171 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH3) = N3.frac (1851401474367122951581781927008897566287600362114313650015869110950861425) (2043823556509153696133884354341339379187768160367351506523682846003640225899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2043823556509153696133884354341339379187768160367351506523682846003640225899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10219117782545768480669421771706696895938840801836757532618414230018201129495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2043823556509153696133884354341339379187768160367351506523682846003640225899 + (1851401474367122951581781927008897566287600362114313650015869110950861425 : Int) * 5) * (10219117782545768480669421771706696895938840801836757532618414230018201129495 : Int) = (2053080563880989310891793263976383867019206162177923074773762191558394533024 : Int) * 5 * 2043823556509153696133884354341339379187768160367351506523682846003640225899 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH3)) = N3.frac (2053080563880989310891793263976383867019206162177923074773762191558394533024) (10219117782545768480669421771706696895938840801836757532618414230018201129495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10219117782545768480669421771706696895938840801836757532618414230018201129495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10219117782545768480669421771706696895938840801836757532618414230018201129495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2053080563880989310891793263976383867019206162177923074773762191558394533024 : Int) * 10219117782545768480669421771706696895938840801836757532618414230018201129495 = (2053080563880989310891793263976383867019206162177923074773762191558394533024 : Int) * 10219117782545768480669421771706696895938840801836757532618414230018201129495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH3)) = q11EdgeS000G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 2 3 q11EdgeS000G004082P05LogH3 q11EdgeS000G004082P05LogH2 q11EdgeS000G004082P05LogH3_exact hBridge32
theorem q11EdgeS000G004082P05LogH1_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 1 5 = q11EdgeS000G004082P05LogH1 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH1 = N3.frac (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771) (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH2 = N3.frac (2053080563880989310891793263976383867019206162177923074773762191558394533024) (10219117782545768480669421771706696895938840801836757532618414230018201129495) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10219117782545768480669421771706696895938840801836757532618414230018201129495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (2053080563880989310891793263976383867019206162177923074773762191558394533024 : Int) * (11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931 : Int) = (14784422609380463230973133742936250658667805895439154641265511145342317310057745335366286671925280 : Int) * 5706242688526834963587169 * 10219117782545768480669421771706696895938840801836757532618414230018201129495 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH2) = N3.frac (14784422609380463230973133742936250658667805895439154641265511145342317310057745335366286671925280) (11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931 + (14784422609380463230973133742936250658667805895439154641265511145342317310057745335366286671925280 : Int) * 3) * (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 : Int) = (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771 : Int) * 3 * 11662553225969270792604249696513800362087596607794491638784563879141438187950903805793922734537889931 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH2)) = N3.frac (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771) (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771 : Int) * 34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 = (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771 : Int) * 34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH2)) = q11EdgeS000G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 1 4 q11EdgeS000G004082P05LogH2 q11EdgeS000G004082P05LogH1 q11EdgeS000G004082P05LogH2_exact hBridge32
theorem q11EdgeS000G004082P05LogH0_exact : hsum (q11EdgeS000G004082P05LogY ^ 2) 0 6 = q11EdgeS000G004082P05LogH0 := by
  have hBridge1 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt2 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge6 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge8 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P05LogH0 = N3.frac (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164) (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P05LogH1 = N3.frac (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771) (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793) := rfl
  have hInt19 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36005461425812489904225 : Int) * (11706906493797412182297169097742609114063600025480809102708360412577465139881077041800021594553665771 : Int) * (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) = (140504190059338823143480759938673680731994632618955145236872114669163343285997398217626347533483649625681741119634150260825 : Int) * 5706242688526834963587169 * 34987659677907812377812749089541401086262789823383474916353691637424314563852711417381768203613669793 := rfl
  have hBridge23 : ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH1) = N3.frac (140504190059338823143480759938673680731994632618955145236872114669163343285997398217626347533483649625681741119634150260825) (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 + (140504190059338823143480759938673680731994632618955145236872114669163343285997398217626347533483649625681741119634150260825 : Int) * 1) * (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) = (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164 : Int) * 1 * 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH1)) = N3.frac (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164) (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164 : Int) * 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 = (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164 : Int) * 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P05LogY ^ 2) * q11EdgeS000G004082P05LogH1)) = q11EdgeS000G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 0 5 q11EdgeS000G004082P05LogH1 q11EdgeS000G004082P05LogH0 q11EdgeS000G004082P05LogH1_exact hBridge32
theorem q11EdgeS000G004082P05LogP0_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P05LogP0 := by
  have hBridge1 : q11EdgeS000G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P05LogP1_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P05LogP1 := by
  have hBridge1 : q11EdgeS000G004082P05LogP1 = N3.frac (36005461425812489904225) (5706242688526834963587169) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36005461425812489904225 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 1 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP0 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36005461425812489904225 : Int) * 5706242688526834963587169 = (36005461425812489904225 : Int) * 5706242688526834963587169 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP0 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 0 q11EdgeS000G004082P05LogP0 q11EdgeS000G004082P05LogP1 q11EdgeS000G004082P05LogP0_exact hBridge19
theorem q11EdgeS000G004082P05LogP2_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P05LogP2 := by
  have hBridge1 : q11EdgeS000G004082P05LogP2 = N3.frac (1296393252485671178435210503885717549672850625) (32561205620365961661781613792598437686124261434561) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP1 = N3.frac (36005461425812489904225) (5706242688526834963587169) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32561205620365961661781613792598437686124261434561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36005461425812489904225 : Int) * (36005461425812489904225 : Int) * (32561205620365961661781613792598437686124261434561 : Int) = (1296393252485671178435210503885717549672850625 : Int) * 5706242688526834963587169 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP1 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (1296393252485671178435210503885717549672850625) (32561205620365961661781613792598437686124261434561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32561205620365961661781613792598437686124261434561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32561205620365961661781613792598437686124261434561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1296393252485671178435210503885717549672850625 : Int) * 32561205620365961661781613792598437686124261434561 = (1296393252485671178435210503885717549672850625 : Int) * 32561205620365961661781613792598437686124261434561 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP1 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 1 q11EdgeS000G004082P05LogP1 q11EdgeS000G004082P05LogP2 q11EdgeS000G004082P05LogP1_exact hBridge19
theorem q11EdgeS000G004082P05LogP3_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P05LogP3 := by
  have hBridge1 : q11EdgeS000G004082P05LogP3 = N3.frac (46677237245056425409933282878363682910861165190503736709388981390625) (185802141500832154193989486758303579926160741851577409683971167818512747809) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP2 = N3.frac (1296393252485671178435210503885717549672850625) (32561205620365961661781613792598437686124261434561) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (32561205620365961661781613792598437686124261434561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185802141500832154193989486758303579926160741851577409683971167818512747809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1296393252485671178435210503885717549672850625 : Int) * (36005461425812489904225 : Int) * (185802141500832154193989486758303579926160741851577409683971167818512747809 : Int) = (46677237245056425409933282878363682910861165190503736709388981390625 : Int) * 32561205620365961661781613792598437686124261434561 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP2 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (46677237245056425409933282878363682910861165190503736709388981390625) (185802141500832154193989486758303579926160741851577409683971167818512747809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185802141500832154193989486758303579926160741851577409683971167818512747809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185802141500832154193989486758303579926160741851577409683971167818512747809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46677237245056425409933282878363682910861165190503736709388981390625 : Int) * 185802141500832154193989486758303579926160741851577409683971167818512747809 = (46677237245056425409933282878363682910861165190503736709388981390625 : Int) * 185802141500832154193989486758303579926160741851577409683971167818512747809 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP2 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 2 q11EdgeS000G004082P05LogP2 q11EdgeS000G004082P05LogP3 q11EdgeS000G004082P05LogP2_exact hBridge19
theorem q11EdgeS000G004082P05LogP4_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P05LogP4 := by
  have hBridge1 : q11EdgeS000G004082P05LogP4 = N3.frac (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625) (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP3 = N3.frac (46677237245056425409933282878363682910861165190503736709388981390625) (185802141500832154193989486758303579926160741851577409683971167818512747809) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (185802141500832154193989486758303579926160741851577409683971167818512747809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46677237245056425409933282878363682910861165190503736709388981390625 : Int) * (36005461425812489904225 : Int) * (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 : Int) = (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625 : Int) * 185802141500832154193989486758303579926160741851577409683971167818512747809 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP3 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625) (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625 : Int) * 1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 = (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625 : Int) * 1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP3 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 3 q11EdgeS000G004082P05LogP3 q11EdgeS000G004082P05LogP4 q11EdgeS000G004082P05LogP3_exact hBridge19
theorem q11EdgeS000G004082P05LogP5_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P05LogP5 := by
  have hBridge1 : q11EdgeS000G004082P05LogP5 = N3.frac (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625) (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP4 = N3.frac (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625) (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1680635465090377181064466126436574101537424937850198925726165689698707364288964213562890625 : Int) * (36005461425812489904225 : Int) * (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 : Int) = (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625 : Int) * 1060232111451751890236749972410345487462508782526771967162233079921948926177354891435811157685262721 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP4 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625) (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625 : Int) * 6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 = (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625 : Int) * 6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP4 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 4 q11EdgeS000G004082P05LogP4 q11EdgeS000G004082P05LogP5 q11EdgeS000G004082P05LogP4_exact hBridge19
theorem q11EdgeS000G004082P05LogP6_exact : (q11EdgeS000G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P05LogP6 := by
  have hBridge1 : q11EdgeS000G004082P05LogP6 = N3.frac (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625) (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481) := rfl
  have hBridge2 : q11EdgeS000G004082P05LogP5 = N3.frac (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625) (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849) := rfl
  have hBridge3 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hInt4 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge8 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge10 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge9.trans hBridge8
  have hInt11 : (6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60512055409164009079585294440443435088678995625893617661816933556165778127069507360161562929033806074920400390625 : Int) * (36005461425812489904225 : Int) * (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 : Int) = (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625 : Int) * 6049941734112927634284264130977807611980214044683912629720409397213155119553720381151858564592431289448810400910212349626849 * 5706242688526834963587169 := rfl
  have hBridge15 : (q11EdgeS000G004082P05LogP5 * (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625) (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625 : Int) * 34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 = (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625 : Int) * 34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 := rfl
  have hBridge19 : (q11EdgeS000G004082P05LogP5 * (q11EdgeS000G004082P05LogY ^ 2)) = q11EdgeS000G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05LogY ^ 2) 5 q11EdgeS000G004082P05LogP5 q11EdgeS000G004082P05LogP6 q11EdgeS000G004082P05LogP5_exact hBridge19
def q11EdgeS000G004082P05LogPositive : QI := ⟨((117146306721 : Rat) / 137438953472), ((468585226885 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082P05LogPositive_exact : logPos q11EdgeS000G004082P05LogArgument q11EdgeS000G004082P05LogK = q11EdgeS000G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P05LogArgument q11EdgeS000G004082P05LogK q11EdgeS000G004082P05LogDown q11EdgeS000G004082P05LogUp q11EdgeS000G004082P05LogY q11EdgeS000G004082P05LogH0 q11EdgeS000G004082P05LogP6 q11EdgeS000G004082P05LogPositive
    q11EdgeS000G004082P05LogDown_exact q11EdgeS000G004082P05LogUp_exact q11EdgeS000G004082P05LogY_exact q11EdgeS000G004082P05LogH0_exact q11EdgeS000G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05LogDown = N3.frac (1289262678961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P05LogUp = N3.frac (644631339481) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P05LogY = N3.frac (189751051185) (2388774306737) := rfl
  have hBridge7 : q11EdgeS000G004082P05LogH0 = N3.frac (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164) (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339) := rfl
  have hBridge8 : q11EdgeS000G004082P05LogP6 = N3.frac (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625) (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289262678961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289262678960 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388774306737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388774306736 rfl
  have hInt15 : (0 : Int) * 2388774306737 ≤ (189751051185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189751051185 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G004082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189751051185 : Int) * (66689863265301542800270386200694557412514349124141994072161375484013869658376921590888070558050227833562596151131969996156164 : Int) * (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) = (12654471657974884282353574283807710646132931420202027436394659743047119930796597712815333906066480295447247843174926434430512528417254340 : Int) * 2388774306737 * 66549359075242203977126905440755883731782354491523038926924503369344706315090924192670444210516744183936914410012335845895339 := rfl
  have hBridge21 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0) = N3.frac (12654471657974884282353574283807710646132931420202027436394659743047119930796597712815333906066480295447247843174926434430512528417254340) (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12654471657974884282353574283807710646132931420202027436394659743047119930796597712815333906066480295447247843174926434430512528417254340 : Int) * (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) = (25308943315949768564707148567615421292265862840404054872789319486094239861593195425630667812132960590894495686349852868861025056834508680 : Int) * 1 * 158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) = N3.frac (25308943315949768564707148567615421292265862840404054872789319486094239861593195425630667812132960590894495686349852868861025056834508680) (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82466307612280045606182770767719965319828890304570528190248363113238931550617802000048882120435451490326499405816858282162641983479836825828531189391106720640497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189751051185 : Int) * (2178764476831282754517207632897042348262557342757587183414099795912403404043842217278736039724012317996214123779802668428502558837890625 : Int) * (82466307612280045606182770767719965319828890304570528190248363113238931550617802000048882120435451490326499405816858282162641983479836825828531189391106720640497 : Int) = (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 2388774306737 * 34522435786295254312603598616959970407153815105753304455254877364591046858369130694019961883725460492298528190462227370337422078559964531839634300481 := rfl
  have hBridge31 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) = N3.frac (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625) (82466307612280045606182770767719965319828890304570528190248363113238931550617802000048882120435451490326499405816858282162641983479836825828531189391106720640497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388774306737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189751051185 : Int) * (189751051185 : Int) * (5706242688526834963587169 : Int) = (36005461425812489904225 : Int) * 2388774306737 * 2388774306737 := rfl
  have hBridge36 : (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) = N3.frac (36005461425812489904225) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G004082P05LogY ^ 2) = (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogY) := pow_two q11EdgeS000G004082P05LogY
  have hBridge38 : (q11EdgeS000G004082P05LogY ^ 2) = N3.frac (36005461425812489904225) (5706242688526834963587169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706242688526834963587169 - (36005461425812489904225 : Int) * 1) * (5706242688526834963587169 : Int) = (5670237227101022473682944 : Int) * 1 * 5706242688526834963587169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2)) = N3.frac (5670237227101022473682944) (5706242688526834963587169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82466307612280045606182770767719965319828890304570528190248363113238931550617802000048882120435451490326499405816858282162641983479836825828531189391106720640497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706242688526834963587169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81945958650671177200741667329188145458938000788626461198358464740791199437756856271798885179869949424657434312511453539896564937644414580044229569413183619203072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670237227101022473682944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 5706242688526834963587169 * (81945958650671177200741667329188145458938000788626461198358464740791199437756856271798885179869949424657434312511453539896564937644414580044229569413183619203072 : Int) = (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 82466307612280045606182770767719965319828890304570528190248363113238931550617802000048882120435451490326499405816858282162641983479836825828531189391106720640497 * (5670237227101022473682944 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))) = N3.frac (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625) (81945958650671177200741667329188145458938000788626461198358464740791199437756856271798885179869949424657434312511453539896564937644414580044229569413183619203072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81945958650671177200741667329188145458938000788626461198358464740791199437756856271798885179869949424657434312511453539896564937644414580044229569413183619203072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * (40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 : Int) = (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 1 * 81945958650671177200741667329188145458938000788626461198358464740791199437756856271798885179869949424657434312511453539896564937644414580044229569413183619203072 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2)))) = N3.frac (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625) (40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644631339481 : Int) * 1099511627776 - (1289262678961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289262678961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289262678961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289262678961 : Int) = (1 : Int) * 1099511627776 * (1289262678961 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) / q11EdgeS000G004082P05LogDown) = N3.frac (1) (1289262678961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((25308943315949768564707148567615421292265862840404054872789319486094239861593195425630667812132960590894495686349852868861025056834508680 : Int) * 40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 - (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843) * (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) = (71753856284339438667510348557346354294203665237992002496785383508439367806326137633007726720820074025328940748261561307198425980450042688811116464865056294930085 : Int) * 158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 * 40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) = N3.frac (71753856284339438667510348557346354294203665237992002496785383508439367806326137633007726720820074025328940748261561307198425980450042688811116464865056294930085) (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71753856284339438667510348557346354294203665237992002496785383508439367806326137633007726720820074025328940748261561307198425980450042688811116464865056294930085 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) * (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Int) = (183180433448700745499632178632256690889697294016062773393317087711050610955270784329729982523846421315946177241399439044216812137498385278141088559328726413907029350761714123241 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogK : Rat) * L2.lo)) = N3.frac (183180433448700745499632178632256690889697294016062773393317087711050610955270784329729982523846421315946177241399439044216812137498385278141088559328726413907029350761714123241) (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((25308943315949768564707148567615421292265862840404054872789319486094239861593195425630667812132960590894495686349852868861025056834508680 : Int) * 40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 + (413422849763272480561602455513119372460281114164592514687108833424872512097091340554921333685775254625670122837561261806176372554952058101806640625 : Int) * 158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843) * (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) = (71753856284348533970205140551918709548224953864186128681297004543762484200661484828273862730312282294670027803863326049900852328209778569007325410143296041023835 : Int) * 158971399088753375225825267749311789586642170303857525455927544939644421485812188319466961785686970872514279531120122931896652886784598843 * 40972979325335588600370833664594072729469000394313230599179232370395599718878428135899442589934974712328717156255726769948282468822207290022114784706591809601536 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) = N3.frac (71753856284348533970205140551918709548224953864186128681297004543762484200661484828273862730312282294670027803863326049900852328209778569007325410143296041023835) (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289262678961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((71753856284348533970205140551918709548224953864186128681297004543762484200661484828273862730312282294670027803863326049900852328209778569007325410143296041023835 : Int) * 1289262678961 + (1 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) * (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) = (71753856284698115773768947245297032051696947547530441759010684136454552703630492487358869105649397840793295541868191798830983857036656397820434577568404233550171 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 * 1289262678961 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) / q11EdgeS000G004082P05LogDown)) = N3.frac (71753856284698115773768947245297032051696947547530441759010684136454552703630492487358869105649397840793295541868191798830983857036656397820434577568404233550171) (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((71753856284698115773768947245297032051696947547530441759010684136454552703630492487358869105649397840793295541868191798830983857036656397820434577568404233550171 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896) * (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Int) = (183180433448871776071907960960161091349033270368682409004970157985571785593015366701644604821961668339032366827130904962504172216932506745482868849865793931574003066845132258839 : Int) * 450702772578691474604079170310534800024159004337445536590971556074351596907662709494893868489284721835615888718812994469431107157044280190243262631772509905616896 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) / q11EdgeS000G004082P05LogDown)) + ((q11EdgeS000G004082P05LogK : Rat) * L2.hi)) = N3.frac (183180433448871776071907960960161091349033270368682409004970157985571785593015366701644604821961668339032366827130904962504172216932506745482868849865793931574003066845132258839) (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937170453768 : Int) * 214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 ≤ (183180433448700745499632178632256690889697294016062773393317087711050610955270784329729982523846421315946177241399439044216812137498385278141088559328726413907029350761714123241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168289257890223769221322713080955042987240245429400695363568953592921172179647151355380073080515236881644699756840318811879763285892060737406234651014682120620761144680582742016 rfl
  have hInt114 : (183180433448700745499632178632256690889697294016062773393317087711050610955270784329729982523846421315946177241399439044216812137498385278141088559328726413907029350761714123241 : Int) * 1099511627776 < ((937170453768 : Int)+1) * 214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46622571380468805567762279475871929985705446793883805040298556284451377310166991584613722547691360368156882922342208000402373229269587149939681444610484727379238855319417257983 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogK : Rat) * L2.lo))) = N3.frac (937170453768) 1099511627776 := root129_rdn_cert (937170453768 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937170453770 : Int)-1) * 214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 < (183180433448871776071907960960161091349033270368682409004970157985571785593015366701644604821961668339032366827130904962504172216932506745482868849865793931574003066845132258839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141427531541937438570259656481989525561353466354760886686597348641661515758994397112307468650143202184786312516459679064049182284196883832225634171019423719307506818076653912063 rfl
  have hInt118 : (183180433448871776071907960960161091349033270368682409004970157985571785593015366701644604821961668339032366827130904962504172216932506745482868849865793931574003066845132258839 : Int) * 1099511627776 ≤ (937170453770 : Int) * 214911829270692574789084992556826972972945692223284500403867509877372549489814142939993795628206597249801582679182526812282136515161647887345916095625166848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73484297728755136218825336074837447411592225868523613717270161235711033730819745827686326978063395065015270162722847748232954230964764055120281924605743128692493181923346087936 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) / q11EdgeS000G004082P05LogDown)) + ((q11EdgeS000G004082P05LogK : Rat) * L2.hi))) = N3.frac (937170453770) 1099511627776 := root129_rup_cert (937170453770 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G004082P05LogPositive.lo = N3.frac (117146306721) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G004082P05LogPositive.hi = N3.frac (468585226885) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937170453768 : Int) * 137438953472 = (117146306721 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogK : Rat) * L2.lo))) = q11EdgeS000G004082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937170453770 : Int) * 549755813888 = (468585226885 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G004082P05LogY * q11EdgeS000G004082P05LogP6) / ((1 : Rat) - (q11EdgeS000G004082P05LogY ^ 2))))) + ((q11EdgeS000G004082P05LogUp - q11EdgeS000G004082P05LogDown) / q11EdgeS000G004082P05LogDown)) + ((q11EdgeS000G004082P05LogK : Rat) * L2.hi))) = q11EdgeS000G004082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G004082P05LogValue : QI := ⟨((117146306721 : Rat) / 137438953472), ((468585226885 : Rat) / 549755813888)⟩
theorem q11EdgeS000G004082P05LogValue_exact : logI q11EdgeS000G004082P05LogArgument = q11EdgeS000G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P05LogArgument q11EdgeS000G004082P05LogK q11EdgeS000G004082P05LogPositive q11EdgeS000G004082P05LogValue q11EdgeS000G004082P05LogK_exact q11EdgeS000G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05LogArgument = N3.frac (1465756891095995709651422207873279933689) (625014890895145571705946366805506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt7 : (0 : Int) * 625014890895145571705946366805506250000 < (1465756891095995709651422207873279933689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465756891095995709651422207873279933688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P05LogPositive.lo = N3.frac (117146306721) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G004082P05LogPositive.hi = N3.frac (468585226885) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G004082P05LogValue.lo = N3.frac (117146306721) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G004082P05LogValue.hi = N3.frac (468585226885) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (117146306721 : Int) * 137438953472 = (117146306721 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G004082P05LogPositive.lo = q11EdgeS000G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (468585226885 : Int) * 549755813888 = (468585226885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G004082P05LogPositive.hi = q11EdgeS000G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P05AtanMagnitude : Rat := ((38284694678904526133 : Rat) / 197596657500000000)
def q11EdgeS000G004082P05AtanReduced : Rat := ((197596657500000000 : Rat) / 38284694678904526133)
def q11EdgeS000G004082P05AtanRatio : Rat := ((197596657500000000 : Rat) / 38284694678904526133)
def q11EdgeS000G004082P05AtanDown : Rat := ((2837423993 : Rat) / 549755813888)
def q11EdgeS000G004082P05AtanUp : Rat := ((5674847987 : Rat) / 1099511627776)
def q11EdgeS000G004082P05AtanIndex : Nat := 0
theorem q11EdgeS000G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P05AtanArgument = q11EdgeS000G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P05AtanArgument = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt5 : (0 : Int) * 197596657500000000 ≤ (38284694678904526133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38284694678904526133 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P05AtanMagnitude = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hInt8 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38284694678904526133 : Int) * 197596657500000000 = (38284694678904526133 : Int) * 197596657500000000 := rfl
  have hBridge11 : q11EdgeS000G004082P05AtanArgument = q11EdgeS000G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P05AtanMagnitude = q11EdgeS000G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P05AtanMagnitude = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt5 : (1 : Int) * 197596657500000000 < (38284694678904526133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38087098021404526132 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (197596657500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 197596657500000000 * (38284694678904526133 : Int) = (197596657500000000 : Int) * 1 * (38284694678904526133 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P05AtanMagnitude) = N3.frac (197596657500000000) (38284694678904526133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P05AtanReduced = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hInt14 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (197596657500000000 : Int) * 38284694678904526133 = (197596657500000000 : Int) * 38284694678904526133 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P05AtanMagnitude) = q11EdgeS000G004082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P05AtanIndex_exact : atIdx q11EdgeS000G004082P05AtanReduced = q11EdgeS000G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P05AtanReduced = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (38284694678904526133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38284694678904526132 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (197596657500000000 : Int) * 8 < (1 : Int) * 38284694678904526133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36703921418904526132 rfl
  have hBridge13 : q11EdgeS000G004082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P05AtanIndex]
theorem q11EdgeS000G004082P05AtanRatio_exact : (q11EdgeS000G004082P05AtanReduced - (q11EdgeS000G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P05AtanReduced * ((q11EdgeS000G004082P05AtanIndex : Rat) / 4)) = q11EdgeS000G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P05AtanReduced = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((197596657500000000 : Int) * 1 - (0 : Int) * 38284694678904526133) * (38284694678904526133 : Int) = (197596657500000000 : Int) * 38284694678904526133 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P05AtanReduced - ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (197596657500000000) (38284694678904526133) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197596657500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 38284694678904526133 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P05AtanReduced * ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P05AtanReduced * ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197596657500000000 : Int) * 1 * (38284694678904526133 : Int) = (197596657500000000 : Int) * 38284694678904526133 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P05AtanReduced - ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P05AtanReduced * ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (197596657500000000) (38284694678904526133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P05AtanRatio = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hInt35 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38284694678904526133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (197596657500000000 : Int) * 38284694678904526133 = (197596657500000000 : Int) * 38284694678904526133 := rfl
  have hBridge38 : ((q11EdgeS000G004082P05AtanReduced - ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P05AtanReduced * ((q11EdgeS000G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P05AtanDown_exact : rdn q11EdgeS000G004082P05AtanRatio = q11EdgeS000G004082P05AtanDown := by
  have hBridge1 : q11EdgeS000G004082P05AtanRatio = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hInt2 : 0 < (38284694678904526133 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5674847986 : Int) * 38284694678904526133 ≤ (197596657500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37715491907860581862 rfl
  have hInt4 : (197596657500000000 : Int) * 1099511627776 < ((5674847986 : Int)+1) * 38284694678904526133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569202771043944270 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P05AtanRatio) = N3.frac (5674847986) 1099511627776 := root129_rdn_cert (5674847986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5674847986 : Int) * 549755813888 = (2837423993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P05AtanRatio) = q11EdgeS000G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P05AtanUp_exact : rup q11EdgeS000G004082P05AtanRatio = q11EdgeS000G004082P05AtanUp := by
  have hBridge1 : q11EdgeS000G004082P05AtanRatio = N3.frac (197596657500000000) (38284694678904526133) := rfl
  have hInt2 : 0 < (38284694678904526133 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5674847987 : Int)-1) * 38284694678904526133 < (197596657500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37715491907860581861 rfl
  have hInt4 : (197596657500000000 : Int) * 1099511627776 ≤ (5674847987 : Int) * 38284694678904526133 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 569202771043944271 rfl
  have hBridge5 : (rup q11EdgeS000G004082P05AtanRatio) = N3.frac (5674847987) 1099511627776 := root129_rup_cert (5674847987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P05AtanUp = N3.frac (5674847987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5674847987 : Int) * 1099511627776 = (5674847987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P05AtanRatio) = q11EdgeS000G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P05AtanH0 : Rat := ((8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G004082P05AtanH1 : Rat := ((9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G004082P05AtanH2 : Rat := ((19131276854348850517570629099775196343878947823220675893671840251730066837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G004082P05AtanH3 : Rat := ((9042854024213113336175448670900426274915347464415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G004082P05AtanH4 : Rat := ((3324473545165985761865543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P05AtanP1 : Rat := ((8050974916052064049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G004082P05AtanP2 : Rat := ((64818197098899539761051500433198274401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G004082P05AtanP3 : Rat := ((521849678946958863610019027256039274467013481501129109649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G004082P05AtanP4 : Rat := ((4201398675151788712663457129397068855770755573331195526246047944004091908801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G004082P05AtanP5 : Rat := ((33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G004082P05AtanP6 : Rat := ((272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G004082P05AtanH6_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 6 0 = q11EdgeS000G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P05AtanH5_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 5 1 = q11EdgeS000G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8050974916052064049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH6)) = q11EdgeS000G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 5 0 q11EdgeS000G004082P05AtanH6 q11EdgeS000G004082P05AtanH5 q11EdgeS000G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7fc6f550e463886e : q11EdgeS000G004082P05AtanH4 = N3.frac (3324473545165985761865543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanH4_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 4 2 = q11EdgeS000G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH4 = N3.frac (3324473545165985761865543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fc6f550e463886e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8050974916052064049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-8050974916052064049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH5) = N3.frac (-8050974916052064049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-8050974916052064049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324473545165985761865543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH5)) = N3.frac (3324473545165985761865543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324473545165985761865543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324473545165985761865543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH5)) = q11EdgeS000G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 4 1 q11EdgeS000G004082P05AtanH5 q11EdgeS000G004082P05AtanH4 q11EdgeS000G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c642e898679e7db : q11EdgeS000G004082P05AtanH3 = N3.frac (9042854024213113336175448670900426274915347464415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanH3_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 3 3 = q11EdgeS000G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH3 = N3.frac (9042854024213113336175448670900426274915347464415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c642e898679e7db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH4 = N3.frac (3324473545165985761865543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fc6f550e463886e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8050974916052064049 : Int) * (3324473545165985761865543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-26765253121210029978747361653558457962163607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH4) = N3.frac (-26765253121210029978747361653558457962163607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-26765253121210029978747361653558457962163607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042854024213113336175448670900426274915347464415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH4)) = N3.frac (9042854024213113336175448670900426274915347464415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042854024213113336175448670900426274915347464415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042854024213113336175448670900426274915347464415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH4)) = q11EdgeS000G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 3 2 q11EdgeS000G004082P05AtanH4 q11EdgeS000G004082P05AtanH3 q11EdgeS000G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e72d1a41e236a47 : q11EdgeS000G004082P05AtanH2 = N3.frac (19131276854348850517570629099775196343878947823220675893671840251730066837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanH2_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 2 4 = q11EdgeS000G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH2 = N3.frac (19131276854348850517570629099775196343878947823220675893671840251730066837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e72d1a41e236a47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH3 = N3.frac (9042854024213113336175448670900426274915347464415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1c642e898679e7db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8050974916052064049 : Int) * (9042854024213113336175448670900426274915347464415 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-72803790918460239702830091343642063105249527127127447735379328316335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH3) = N3.frac (-72803790918460239702830091343642063105249527127127447735379328316335) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-72803790918460239702830091343642063105249527127127447735379328316335 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131276854348850517570629099775196343878947823220675893671840251730066837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH3)) = N3.frac (19131276854348850517570629099775196343878947823220675893671840251730066837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131276854348850517570629099775196343878947823220675893671840251730066837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131276854348850517570629099775196343878947823220675893671840251730066837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH3)) = q11EdgeS000G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 2 3 q11EdgeS000G004082P05AtanH3 q11EdgeS000G004082P05AtanH2 q11EdgeS000G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a0d35a6a455bee7 : q11EdgeS000G004082P05AtanH1 = N3.frac (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanH1_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 1 5 = q11EdgeS000G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH1 = N3.frac (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a0d35a6a455bee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH2 = N3.frac (19131276854348850517570629099775196343878947823220675893671840251730066837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e72d1a41e236a47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8050974916052064049 : Int) * (19131276854348850517570629099775196343878947823220675893671840251730066837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-154025430066410032765972136557070239597955840776654798342054473609779143188476707226574843013 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH2) = N3.frac (-154025430066410032765972136557070239597955840776654798342054473609779143188476707226574843013) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-154025430066410032765972136557070239597955840776654798342054473609779143188476707226574843013 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH2)) = N3.frac (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH2)) = q11EdgeS000G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 1 4 q11EdgeS000G004082P05AtanH2 q11EdgeS000G004082P05AtanH1 q11EdgeS000G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba2d1cf14af19c3b : q11EdgeS000G004082P05AtanH0 = N3.frac (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanH0_exact : hsum (-q11EdgeS000G004082P05AtanDown ^ 2) 0 6 = q11EdgeS000G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge8 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (-8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P05AtanH0 = N3.frac (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba2d1cf14af19c3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P05AtanH1 = N3.frac (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a0d35a6a455bee7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8050974916052064049 : Int) * (9636818734291227125772898366245601884315572838385527834611162074568045624281185879841684403327867 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-77585785900319270431242638288607091209359241712552304849595035678029916294428640430555602433807269709801569830553483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH1) = N3.frac (-77585785900319270431242638288607091209359241712552304849595035678029916294428640430555602433807269709801569830553483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-77585785900319270431242638288607091209359241712552304849595035678029916294428640430555602433807269709801569830553483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH1)) = N3.frac (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P05AtanDown ^ 2)) * q11EdgeS000G004082P05AtanH1)) = q11EdgeS000G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P05AtanDown ^ 2) 0 5 q11EdgeS000G004082P05AtanH1 q11EdgeS000G004082P05AtanH0 q11EdgeS000G004082P05AtanH1_exact hBridge33
theorem q11EdgeS000G004082P05AtanP0_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a790982bb97c050 : q11EdgeS000G004082P05AtanP1 = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP1_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP1 = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a790982bb97c050
  have hBridge2 : q11EdgeS000G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP0 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8050974916052064049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (8050974916052064049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP0 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 0 q11EdgeS000G004082P05AtanP0 q11EdgeS000G004082P05AtanP1 q11EdgeS000G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3e3f8bb5055fccdc : q11EdgeS000G004082P05AtanP2 = N3.frac (64818197098899539761051500433198274401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP2_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP2 = N3.frac (64818197098899539761051500433198274401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e3f8bb5055fccdc
  have hBridge2 : q11EdgeS000G004082P05AtanP1 = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4a790982bb97c050
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8050974916052064049 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (64818197098899539761051500433198274401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP1 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (64818197098899539761051500433198274401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64818197098899539761051500433198274401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (64818197098899539761051500433198274401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP1 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 1 q11EdgeS000G004082P05AtanP1 q11EdgeS000G004082P05AtanP2 q11EdgeS000G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98c0d6b74ba027b2 : q11EdgeS000G004082P05AtanP3 = N3.frac (521849678946958863610019027256039274467013481501129109649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP3_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP3 = N3.frac (521849678946958863610019027256039274467013481501129109649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98c0d6b74ba027b2
  have hBridge2 : q11EdgeS000G004082P05AtanP2 = N3.frac (64818197098899539761051500433198274401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e3f8bb5055fccdc
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64818197098899539761051500433198274401 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (521849678946958863610019027256039274467013481501129109649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP2 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (521849678946958863610019027256039274467013481501129109649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521849678946958863610019027256039274467013481501129109649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (521849678946958863610019027256039274467013481501129109649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP2 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 2 q11EdgeS000G004082P05AtanP2 q11EdgeS000G004082P05AtanP3 q11EdgeS000G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_daa99714842e0688 : q11EdgeS000G004082P05AtanP4 = N3.frac (4201398675151788712663457129397068855770755573331195526246047944004091908801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP4_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP4 = N3.frac (4201398675151788712663457129397068855770755573331195526246047944004091908801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_daa99714842e0688
  have hBridge2 : q11EdgeS000G004082P05AtanP3 = N3.frac (521849678946958863610019027256039274467013481501129109649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98c0d6b74ba027b2
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521849678946958863610019027256039274467013481501129109649 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4201398675151788712663457129397068855770755573331195526246047944004091908801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP3 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (4201398675151788712663457129397068855770755573331195526246047944004091908801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4201398675151788712663457129397068855770755573331195526246047944004091908801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4201398675151788712663457129397068855770755573331195526246047944004091908801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP3 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 3 q11EdgeS000G004082P05AtanP3 q11EdgeS000G004082P05AtanP4 q11EdgeS000G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c0815f12d27bb0d : q11EdgeS000G004082P05AtanP5 = N3.frac (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP5_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP5 = N3.frac (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c0815f12d27bb0d
  have hBridge2 : q11EdgeS000G004082P05AtanP4 = N3.frac (4201398675151788712663457129397068855770755573331195526246047944004091908801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_daa99714842e0688
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4201398675151788712663457129397068855770755573331195526246047944004091908801 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP4 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP4 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 4 q11EdgeS000G004082P05AtanP4 q11EdgeS000G004082P05AtanP5 q11EdgeS000G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb9ac1cd0b5af7a4 : q11EdgeS000G004082P05AtanP6 = N3.frac (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanP6_exact : (q11EdgeS000G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P05AtanP6 = N3.frac (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eb9ac1cd0b5af7a4
  have hBridge2 : q11EdgeS000G004082P05AtanP5 = N3.frac (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c0815f12d27bb0d
  have hBridge3 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2837423993 : Int) * (2837423993 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (8050974916052064049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P05AtanDown ^ 2) = (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanDown) := pow_two q11EdgeS000G004082P05AtanDown
  have hBridge10 : (q11EdgeS000G004082P05AtanDown ^ 2) = N3.frac (8050974916052064049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33825355345981425244677062708590924714229503300619876293035290098417371585328388933056318795249 : Int) * (8050974916052064049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P05AtanP5 * (q11EdgeS000G004082P05AtanDown ^ 2)) = N3.frac (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P05AtanP5 * (q11EdgeS000G004082P05AtanDown ^ 2)) = q11EdgeS000G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P05AtanDown ^ 2) 5 q11EdgeS000G004082P05AtanP5 q11EdgeS000G004082P05AtanP6 q11EdgeS000G004082P05AtanP5_exact hBridge19
def q11EdgeS000G004082P05AtanSeries : QI := ⟨((97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Rat) / (45045 * 2 ^ 507)), ((97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G004082P05AtanShifted : QI := ⟨((97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Rat) / (45045 * 2 ^ 507)), ((97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G004082P05AtanPositive : QI := ⟨((563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G004082P05AtanValue : QI := ⟨((430358507145 : Rat) / 274877906944), ((860717014291 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b39c59a3ae1129ec : q11EdgeS000G004082P05AtanSeries.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69f82bf0f48e5b5d : q11EdgeS000G004082P05AtanSeries.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanSeries_exact : atser q11EdgeS000G004082P05AtanRatio = q11EdgeS000G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P05AtanRatio q11EdgeS000G004082P05AtanDown q11EdgeS000G004082P05AtanUp q11EdgeS000G004082P05AtanH0 q11EdgeS000G004082P05AtanP6 q11EdgeS000G004082P05AtanSeries
    q11EdgeS000G004082P05AtanDown_exact q11EdgeS000G004082P05AtanUp_exact q11EdgeS000G004082P05AtanH0_exact q11EdgeS000G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05AtanDown = N3.frac (2837423993) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G004082P05AtanUp = N3.frac (5674847987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G004082P05AtanH0 = N3.frac (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ba2d1cf14af19c3b
  have hBridge7 : q11EdgeS000G004082P05AtanP6 = N3.frac (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eb9ac1cd0b5af7a4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2837423993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2837423993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2837423993 : Int) * (8737711308326539390844568689969559190323273621376704900779363950289853230130926996546797129080845085235568021560608962677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (24792591710153143546241983734656205686256909999598260176752051671831688859622042791333310321357507881563530761359613174390561309261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) = N3.frac (24792591710153143546241983734656205686256909999598260176752051671831688859622042791333310321357507881563530761359613174390561309261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2837423993 : Int) * (272327087417044041004999783264453256161542349965706787143339321054835957634543229779398170758350740875599464903201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) = N3.frac (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat)) = N3.frac (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((24792591710153143546241983734656205686256909999598260176752051671831688859622042791333310321357507881563530761359613174390561309261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) - ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat))) = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((24792591710153143546241983734656205686256909999598260176752051671831688859622042791333310321357507881563530761359613174390561309261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (772707411780929159085262217994359533059735347678299165043454919701321614871384485771776466810055397269751749974303939901593 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (97410313824095187040787225961367765228123856862018684207121027616264327581647689675485209895784467578034575105052625401194502909835399863201810163272781537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) + ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat))) = N3.frac (97410313824095187040787225961367765228123856862018684207121027616264327581647689675485209895784467578034575105052625401194502909835399863201810163272781537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5674847987 : Int) * 549755813888 - (2837423993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G004082P05AtanUp - q11EdgeS000G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((97410313824095187040787225961367765228123856862018684207121027616264327581647689675485209895784467578034575105052625401194502909835399863201810163272781537 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) + ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P05AtanUp - q11EdgeS000G004082P05AtanDown)) = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P05AtanSeries.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b39c59a3ae1129ec
  have hBridge52 : q11EdgeS000G004082P05AtanSeries.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69f82bf0f48e5b5d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) - ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat))) = q11EdgeS000G004082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanH0) + ((q11EdgeS000G004082P05AtanDown * q11EdgeS000G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P05AtanUp - q11EdgeS000G004082P05AtanDown)) = q11EdgeS000G004082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4f34c3f0a813e001 : q11EdgeS000G004082P05AtanShifted.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb8042e15aac8299 : q11EdgeS000G004082P05AtanShifted.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanShifted_exact : atanS q11EdgeS000G004082P05AtanReduced = q11EdgeS000G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P05AtanReduced q11EdgeS000G004082P05AtanRatio q11EdgeS000G004082P05AtanIndex q11EdgeS000G004082P05AtanSeries q11EdgeS000G004082P05AtanShifted
    q11EdgeS000G004082P05AtanIndex_exact q11EdgeS000G004082P05AtanRatio_exact q11EdgeS000G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05AtanSeries.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b39c59a3ae1129ec
  have hBridge5 : q11EdgeS000G004082P05AtanSeries.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69f82bf0f48e5b5d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P05AtanSeries.lo) = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P05AtanSeries.hi) = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P05AtanShifted.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f34c3f0a813e001
  have hBridge17 : q11EdgeS000G004082P05AtanShifted.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb8042e15aac8299
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P05AtanSeries.lo) = q11EdgeS000G004082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P05AtanSeries.hi) = q11EdgeS000G004082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0171b03a623ec38 : q11EdgeS000G004082P05AtanPositive.lo = N3.frac (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65948226e82de768 : q11EdgeS000G004082P05AtanPositive.hi = N3.frac (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P05AtanPositive_exact : atanP q11EdgeS000G004082P05AtanMagnitude = q11EdgeS000G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P05AtanMagnitude q11EdgeS000G004082P05AtanReduced q11EdgeS000G004082P05AtanShifted q11EdgeS000G004082P05AtanPositive
    q11EdgeS000G004082P05AtanReduced_exact q11EdgeS000G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05AtanMagnitude = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt7 : (1 : Int) * 197596657500000000 < (38284694678904526133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38087098021404526132 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P05AtanShifted.lo = N3.frac (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f34c3f0a813e001
  have hBridge24 : q11EdgeS000G004082P05AtanShifted.hi = N3.frac (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb8042e15aac8299
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (97410313841260612266493264787366794429299781696301594770639536587266613378318206029871970437571477882294218152036805590692032368859503142556490438128963297 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P05AtanShifted.hi) = N3.frac (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (97410313824095187040787225956012902864482017789557817036420116052160361622237076461734067302254308786975880618654214486200819006756020235879883859754742047 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P05AtanShifted.lo) = N3.frac (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P05AtanPositive.lo = N3.frac (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0171b03a623ec38
  have hBridge46 : q11EdgeS000G004082P05AtanPositive.hi = N3.frac (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65948226e82de768
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P05AtanShifted.hi) = q11EdgeS000G004082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P05AtanShifted.lo) = q11EdgeS000G004082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P05AtanValue_exact : atanI q11EdgeS000G004082P05AtanArgument = q11EdgeS000G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P05AtanArgument q11EdgeS000G004082P05AtanMagnitude q11EdgeS000G004082P05AtanPositive q11EdgeS000G004082P05AtanValue
    q11EdgeS000G004082P05AtanMagnitude_exact q11EdgeS000G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05AtanArgument = N3.frac (38284694678904526133) (197596657500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (197596657500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197596657499999999 rfl
  have hInt7 : (0 : Int) * 197596657500000000 ≤ (38284694678904526133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38284694678904526133 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P05AtanPositive.lo = N3.frac (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0171b03a623ec38
  have hBridge10 : q11EdgeS000G004082P05AtanPositive.hi = N3.frac (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65948226e82de768
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721434028580 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 257389064890699699842169850371235503534181386360174195824742894399887862817296214762674555985877448573168389179283234736437634111849165456323943473572945742201263275114496 rfl
  have hInt13 : (563605253192676076089838153436285843476111874010783470140947758513520876769601820169623253681531607284939806349281600098693873661415053920336462739839518837102140374319971 : Int) * 1099511627776 < ((1721434028580 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102595993538699007518045310501809427646479358180865485430810962230703804319052821674622566350109740779521285348367994264075528293203099021427969429902254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P05AtanPositive.lo) = N3.frac (1721434028580) 1099511627776 := root129_rdn_cert (1721434028580 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721434028582 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257389066869738487798202667040299822044652599268042740517293728460497807763424449941087619630049154855571802396586375601972139155629313045540890810337087210190240871350271 rfl
  have hInt17 : (563605253193003480594997034852382915816258015197281106328952110143771284140343417149922396998279430063701425046849112932673722435399583161550969442718170304792718786493597 : Int) * 1099511627776 ≤ (1721434028582 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102595991559660219562012493832745109136008145272996940738260128170093859372924586496209502705938034497117872131064853398541023249422951432211022093138112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G004082P05AtanPositive.hi) = N3.frac (1721434028582) 1099511627776 := root129_rup_cert (1721434028582 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P05AtanValue.lo = N3.frac (430358507145) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G004082P05AtanValue.hi = N3.frac (860717014291) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721434028580 : Int) * 274877906944 = (430358507145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P05AtanPositive.lo) = q11EdgeS000G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721434028582 : Int) * 549755813888 = (860717014291 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P05AtanPositive.hi) = q11EdgeS000G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P05 : EV := ⟨⟨((-952575652819 : Rat) / 1099511627776), ((-59535978301 : Rat) / 68719476736)⟩, ⟨((117146306721 : Rat) / 274877906944), ((468585226885 : Rat) / 1099511627776)⟩, ⟨((430358507145 : Rat) / 274877906944), ((860717014291 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082P05AtU_exact : edge q11EdgeS000G004082P05U q11EdgeS000G004082Y = q11EdgeS000G004082P05 := by
  refine q11Edge082_exact q11EdgeS000G004082P05U q11EdgeS000G004082Y q11EdgeS000G004082P05LogArgument q11EdgeS000G004082P05AtanArgument q11EdgeS000G004082P05LogValue q11EdgeS000G004082P05AtanValue q11EdgeS000G004082P05
    q11EdgeS000G004082P05LogArgument_exact q11EdgeS000G004082P05AtanArgument_exact q11EdgeS000G004082P05LogValue_exact q11EdgeS000G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P05U = N3.frac (38284694678904526133) (25000297816129022500) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (25000297816129022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000297816129022499 rfl
  have hInt18 : (0 : Int) * 25000297816129022500 ≤ (38284694678904526133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38284694678904526133 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P05LogValue.lo = N3.frac (117146306721) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G004082P05LogValue.hi = N3.frac (468585226885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (117146306721 : Int) * (274877906944 : Int) = (117146306721 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) = N3.frac (117146306721) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (468585226885 : Int) * (1099511627776 : Int) = (468585226885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) = N3.frac (468585226885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P05AtanValue.lo = N3.frac (430358507145) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G004082P05AtanValue.hi = N3.frac (860717014291) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((117146306721 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157731600223 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-157731600223) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6872029536674199869052682240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38284694678904526133 : Int) * (-157731600223 : Int) * (6872029536674199869052682240000 : Int) = (-6038706155752584067595612127659 : Int) * 25000297816129022500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-6038706155752584067595612127659) (6872029536674199869052682240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (430358507145 : Int) * (42950184604213749181579264 : Int) = (531483765865886673984375 : Int) * 10000119126451609 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.lo) = N3.frac (531483765865886673984375) (42950184604213749181579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6872029536674199869052682240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6872029536674199869052682240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6038706155752584067595612127659 : Int) * 42950184604213749181579264 + (531483765865886673984375 : Int) * 6872029536674199869052682240000) * (6872029536674199869052682240000 : Int) = (-5953668753214042199758112127659 : Int) * 6872029536674199869052682240000 * 42950184604213749181579264 := rfl
  have hBridge57 : ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.lo)) = N3.frac (-5953668753214042199758112127659) (6872029536674199869052682240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((468585226885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630926400891 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-630926400891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25000297816129022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38284694678904526133 : Int) * (-630926400891 : Int) * (27488118146696799476210728960000 : Int) = (-24154824622972051575703543984503 : Int) * 25000297816129022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-24154824622972051575703543984503) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (860717014291 : Int) * (85900369208427498363158528 : Int) = (1062967531733008327078125 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.hi) = N3.frac (1062967531733008327078125) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27488118146696799476210728960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-24154824622972051575703543984503 : Int) * 85900369208427498363158528 + (1062967531733008327078125 : Int) * 27488118146696799476210728960000) * (27488118146696799476210728960000 : Int) = (-23814675012817488911038543984503 : Int) * 27488118146696799476210728960000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.hi)) = N3.frac (-23814675012817488911038543984503) (27488118146696799476210728960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6872029536674199869052682240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-952575652819 : Int) * 6872029536674199869052682240000 ≤ (-5953668753214042199758112127659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3396071580545480927893432303616 rfl
  have hInt80 : (-5953668753214042199758112127659 : Int) * 1099511627776 < ((-952575652819 : Int)+1) * 6872029536674199869052682240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3475957956128718941159249936383 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.lo))) = N3.frac (-952575652819) 1099511627776 := root129_rdn_cert (-952575652819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27488118146696799476210728960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-952575652816 : Int)-1) * 27488118146696799476210728960000 < (-23814675012817488911038543984503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137036639159649453581031964671 rfl
  have hInt84 : (-23814675012817488911038543984503 : Int) * 1099511627776 ≤ (-952575652816 : Int) * 27488118146696799476210728960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26351081507537150022629696995328 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.hi))) = N3.frac (-952575652816) 1099511627776 := root129_rup_cert (-952575652816 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P05.g.lo = N3.frac (-952575652819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-952575652819 : Int) * 1099511627776 = (-952575652819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.lo))) = q11EdgeS000G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P05.g.hi = N3.frac (-59535978301) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-952575652816 : Int) * 68719476736 = (-59535978301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P05AtanValue.hi))) = q11EdgeS000G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P05.l.lo = N3.frac (117146306721) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117146306721 : Int) * 274877906944 = (117146306721 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.lo) = q11EdgeS000G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P05.l.hi = N3.frac (468585226885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (468585226885 : Int) * 1099511627776 = (468585226885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P05LogValue.hi) = q11EdgeS000G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P05.a.lo = N3.frac (430358507145) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430358507145 : Int) * 274877906944 = (430358507145 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G004082P05AtanValue.lo = q11EdgeS000G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P05.a.hi = N3.frac (860717014291) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860717014291 : Int) * 549755813888 = (860717014291 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082P05AtanValue.hi = q11EdgeS000G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P05_exact : edge (q11EdgeS000G004082X - pinnedEdge 5) q11EdgeS000G004082Y = q11EdgeS000G004082P05 := by
  rw [q11EdgeS000G004082P05U_exact]
  exact q11EdgeS000G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
