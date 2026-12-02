/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P03U : Rat := ((1805498159106398752359 : Rat) / 1793410527468525861250)
def q11EdgeS004G039082P03LogArgument : Rat := ((6821947536408715370245869758665551808064881 : Rat) / 3216321320034936152694499240160054251562500)
def q11EdgeS004G039082P03AtanArgument : Rat := ((1805498159106398752359 : Rat) / 1887358983837500000000)
theorem q11EdgeS004G039082P03U_exact : q11EdgeS004G039082X - pinnedEdge 3 = q11EdgeS004G039082P03U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (20 : Int) * 7173642109874103445000) * (1793410527468525861250 : Int) = (1805498159106398752359 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 3) = N3.frac (1805498159106398752359) (1793410527468525861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P03U = N3.frac (1805498159106398752359) (1793410527468525861250) := rfl
  have hInt9 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1805498159106398752359 : Int) * 1793410527468525861250 = (1805498159106398752359 : Int) * 1793410527468525861250 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 3) = q11EdgeS004G039082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P03LogArgument_exact : q11EdgeS004G039082P03U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P03LogArgument := by
  have hBridge1 : q11EdgeS004G039082P03U = N3.frac (1805498159106398752359) (1793410527468525861250) := rfl
  have hInt2 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1805498159106398752359 : Int) * (1805498159106398752359 : Int) * (3216321320034936152694499240160054251562500 : Int) = (3259823602536594784019463508665551808064881 : Int) * 1793410527468525861250 * 1793410527468525861250 := rfl
  have hBridge6 : (q11EdgeS004G039082P03U * q11EdgeS004G039082P03U) = N3.frac (3259823602536594784019463508665551808064881) (3216321320034936152694499240160054251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03U ^ 2) = (q11EdgeS004G039082P03U * q11EdgeS004G039082P03U) := pow_two q11EdgeS004G039082P03U
  have hBridge8 : (q11EdgeS004G039082P03U ^ 2) = N3.frac (3259823602536594784019463508665551808064881) (3216321320034936152694499240160054251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3259823602536594784019463508665551808064881 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 3216321320034936152694499240160054251562500) * (3216321320034936152694499240160054251562500 : Int) = (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P03U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P03LogArgument = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := rfl
  have hInt23 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 = (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 := rfl
  have hBridge26 : ((q11EdgeS004G039082P03U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P03AtanArgument_exact : q11EdgeS004G039082P03U / q11EdgeS004G039082Y = q11EdgeS004G039082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P03U = N3.frac (1805498159106398752359) (1793410527468525861250) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1805498159106398752359 : Int) * 1434728421974820689 * (1887358983837500000000 : Int) = (1805498159106398752359 : Int) * 1793410527468525861250 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P03U / q11EdgeS004G039082Y) = N3.frac (1805498159106398752359) (1887358983837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P03AtanArgument = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hInt10 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1805498159106398752359 : Int) * 1887358983837500000000 = (1805498159106398752359 : Int) * 1887358983837500000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P03U / q11EdgeS004G039082Y) = q11EdgeS004G039082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P03LogK : Int := 1
def q11EdgeS004G039082P03LogDown : Rat := ((72878394037 : Rat) / 68719476736)
def q11EdgeS004G039082P03LogUp : Rat := ((1166054304593 : Rat) / 1099511627776)
def q11EdgeS004G039082P03LogY : Rat := ((4158917301 : Rat) / 141597870773)
theorem q11EdgeS004G039082P03LogK_exact : logRed q11EdgeS004G039082P03LogArgument = q11EdgeS004G039082P03LogK := by
  have hBridge1 : q11EdgeS004G039082P03LogArgument = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := rfl
  have hInt2 : (3216321320034936152694499240160054251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1387693948644486271495819752495485001200021 : Int) * 6821947536408715370245869758665551808064881 + (-2943354961233072946662296865294704966587249 : Int) * 3216321320034936152694499240160054251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P03LogArgument.num = (6821947536408715370245869758665551808064881 : Int) ∧ q11EdgeS004G039082P03LogArgument.den = (3216321320034936152694499240160054251562500 : Nat) := N3.canonical hInt2 (1387693948644486271495819752495485001200021) (-2943354961233072946662296865294704966587249) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6821947536408715370245869758665551808064881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6821947536408715370245869758665551808064881 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6821947536408715370245869758665551808064881 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3216321320034936152694499240160054251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (3216321320034936152694499240160054251562500 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 3216321320034936152694499240160054251562500 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6432642640069872305388998480320108503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6821947536408715370245869758665551808064881 : Int) * 1 * (6432642640069872305388998480320108503125000 : Int) = (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P03LogArgument / pow2z (1 : Int)) = N3.frac (6821947536408715370245869758665551808064881) (6432642640069872305388998480320108503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6432642640069872305388998480320108503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6432642640069872305388998480320108503124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6821947536408715370245869758665551808064881 : Int) * 3 ≤ (4 : Int) * 6432642640069872305388998480320108503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5264727951053343110818384645283778588305357 rfl
  have hBridge42 : (q11EdgeS004G039082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6432642640069872305388998480320108503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6432642640069872305388998480320108503124999 rfl
  have hInt45 : (2 : Int) * 6432642640069872305388998480320108503125000 ≤ (6821947536408715370245869758665551808064881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7600557329086401499959612315356438417944643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6821947536408715370245869758665551808064881 : Int) - (Nat.log2 3216321320034936152694499240160054251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G039082P03LogDown_exact : rdn (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK) = q11EdgeS004G039082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogArgument = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := rfl
  have hInt10 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6432642640069872305388998480320108503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6821947536408715370245869758665551808064881 : Int) * 1 * (6432642640069872305388998480320108503125000 : Int) = (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK) = N3.frac (6821947536408715370245869758665551808064881) (6432642640069872305388998480320108503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6432642640069872305388998480320108503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1166054304592 : Int) * 6432642640069872305388998480320108503125000 ≤ (6821947536408715370245869758665551808064881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3697756621498298674244231897269299079734656 rfl
  have hInt18 : (6821947536408715370245869758665551808064881 : Int) * 1099511627776 < ((1166054304592 : Int)+1) * 6432642640069872305388998480320108503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2734886018571573631144766583050809423390343 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK)) = N3.frac (1166054304592) 1099511627776 := root129_rdn_cert (1166054304592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P03LogDown = N3.frac (72878394037) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1166054304592 : Int) * 68719476736 = (72878394037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK)) = q11EdgeS004G039082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P03LogUp_exact : rup (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK) = q11EdgeS004G039082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogArgument = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := rfl
  have hInt10 : (3216321320034936152694499240160054251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6432642640069872305388998480320108503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6821947536408715370245869758665551808064881 : Int) * 1 * (6432642640069872305388998480320108503125000 : Int) = (6821947536408715370245869758665551808064881 : Int) * 3216321320034936152694499240160054251562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK) = N3.frac (6821947536408715370245869758665551808064881) (6432642640069872305388998480320108503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6432642640069872305388998480320108503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1166054304593 : Int)-1) * 6432642640069872305388998480320108503125000 < (6821947536408715370245869758665551808064881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3697756621498298674244231897269299079734655 rfl
  have hInt18 : (6821947536408715370245869758665551808064881 : Int) * 1099511627776 ≤ (1166054304593 : Int) * 6432642640069872305388998480320108503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2734886018571573631144766583050809423390344 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK)) = N3.frac (1166054304593) 1099511627776 := root129_rup_cert (1166054304593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P03LogUp = N3.frac (1166054304593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1166054304593 : Int) * 1099511627776 = (1166054304593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P03LogArgument / pow2z q11EdgeS004G039082P03LogK)) = q11EdgeS004G039082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P03LogY_exact : logCoordinate q11EdgeS004G039082P03LogDown = q11EdgeS004G039082P03LogY := by
  have hBridge1 : q11EdgeS004G039082P03LogDown = N3.frac (72878394037) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((72878394037 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (4158917301 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P03LogDown - (1 : Rat)) = N3.frac (4158917301) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((72878394037 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (141597870773 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P03LogDown + (1 : Rat)) = N3.frac (141597870773) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4158917301 : Int) * 68719476736 * (141597870773 : Int) = (4158917301 : Int) * 68719476736 * (141597870773 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P03LogDown - (1 : Rat)) / (q11EdgeS004G039082P03LogDown + (1 : Rat))) = N3.frac (4158917301) (141597870773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P03LogDown = ((q11EdgeS004G039082P03LogDown - (1 : Rat)) / (q11EdgeS004G039082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P03LogDown = N3.frac (4158917301) (141597870773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt23 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4158917301 : Int) * 141597870773 = (4158917301 : Int) * 141597870773 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P03LogDown = q11EdgeS004G039082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P03LogH0 : Rat := ((16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244 : Rat) / 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245)
def q11EdgeS004G039082P03LogH1 : Rat := ((808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797 : Rat) / 2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215)
def q11EdgeS004G039082P03LogH2 : Rat := ((8065068213313778056772800195541217960722559052427911816538060964064 : Rat) / 40300491378850334955035482357283999240442915243175996147264188634445)
def q11EdgeS004G039082P03LogH3 : Rat := ((402270696564807668721225249587891438386925045 : Rat) / 2814005432003369695409630856632073750436460887)
def q11EdgeS004G039082P03LogH4 : Rat := ((20064108765451663446748 : Rat) / 180449613067024868557761)
def q11EdgeS004G039082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P03LogP1 : Rat := ((17296593116557124601 : Rat) / 20049957007447207617529)
def q11EdgeS004G039082P03LogP2 : Rat := ((299172133439731304533132081253039409201 : Rat) / 402000776000481385058518693804581964348065841)
def q11EdgeS004G039082P03LogP3 : Rat := ((5174658663919366038350401011105304801311122821204382853801 : Rat) / 8060098275770066991007096471456799848088583048635199229452837726889)
def q11EdgeS004G039082P03LogP4 : Rat := ((89503965426880393841463008024812372438941754269888070876708297170791123458401 : Rat) / 161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281)
def q11EdgeS004G039082P03LogP5 : Rat := ((1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001 : Rat) / 3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649)
def q11EdgeS004G039082P03LogP6 : Rat := ((26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601 : Rat) / 64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321)
theorem q11EdgeS004G039082P03LogH6_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 6 0 = q11EdgeS004G039082P03LogH6 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P03LogH5_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 5 1 = q11EdgeS004G039082P03LogH5 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20049957007447207617529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH6)) = q11EdgeS004G039082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 5 0 q11EdgeS004G039082P03LogH6 q11EdgeS004G039082P03LogH5 q11EdgeS004G039082P03LogH6_exact hBridge32
theorem q11EdgeS004G039082P03LogH4_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 4 2 = q11EdgeS004G039082P03LogH4 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH4 = N3.frac (20064108765451663446748) (180449613067024868557761) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (1 : Int) * (20049957007447207617529 : Int) = (1572417556050647691 : Int) * 20049957007447207617529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH5) = N3.frac (1572417556050647691) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180449613067024868557761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20049957007447207617529 + (1572417556050647691 : Int) * 9) * (180449613067024868557761 : Int) = (20064108765451663446748 : Int) * 9 * 20049957007447207617529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH5)) = N3.frac (20064108765451663446748) (180449613067024868557761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180449613067024868557761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180449613067024868557761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20064108765451663446748 : Int) * 180449613067024868557761 = (20064108765451663446748 : Int) * 180449613067024868557761 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH5)) = q11EdgeS004G039082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 4 1 q11EdgeS004G039082P03LogH5 q11EdgeS004G039082P03LogH4 q11EdgeS004G039082P03LogH5_exact hBridge32
theorem q11EdgeS004G039082P03LogH3_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 3 3 = q11EdgeS004G039082P03LogH3 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH3 = N3.frac (402270696564807668721225249587891438386925045) (2814005432003369695409630856632073750436460887) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH4 = N3.frac (20064108765451663446748) (180449613067024868557761) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180449613067024868557761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (20064108765451663446748 : Int) * (402000776000481385058518693804581964348065841 : Int) = (38560080618040523243793683329924862694172 : Int) * 20049957007447207617529 * 180449613067024868557761 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH4) = N3.frac (38560080618040523243793683329924862694172) (402000776000481385058518693804581964348065841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2814005432003369695409630856632073750436460887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402000776000481385058518693804581964348065841 + (38560080618040523243793683329924862694172 : Int) * 7) * (2814005432003369695409630856632073750436460887 : Int) = (402270696564807668721225249587891438386925045 : Int) * 7 * 402000776000481385058518693804581964348065841 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH4)) = N3.frac (402270696564807668721225249587891438386925045) (2814005432003369695409630856632073750436460887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2814005432003369695409630856632073750436460887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2814005432003369695409630856632073750436460887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402270696564807668721225249587891438386925045 : Int) * 2814005432003369695409630856632073750436460887 = (402270696564807668721225249587891438386925045 : Int) * 2814005432003369695409630856632073750436460887 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH4)) = q11EdgeS004G039082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 3 2 q11EdgeS004G039082P03LogH4 q11EdgeS004G039082P03LogH3 q11EdgeS004G039082P03LogH4_exact hBridge32
theorem q11EdgeS004G039082P03LogH2_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 2 4 = q11EdgeS004G039082P03LogH2 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH2 = N3.frac (8065068213313778056772800195541217960722559052427911816538060964064) (40300491378850334955035482357283999240442915243175996147264188634445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH3 = N3.frac (402270696564807668721225249587891438386925045) (2814005432003369695409630856632073750436460887) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2814005432003369695409630856632073750436460887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (402270696564807668721225249587891438386925045 : Int) * (8060098275770066991007096471456799848088583048635199229452837726889 : Int) = (993987508742213153140744816883622526795200758542517417044647435 : Int) * 20049957007447207617529 * 2814005432003369695409630856632073750436460887 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH3) = N3.frac (993987508742213153140744816883622526795200758542517417044647435) (8060098275770066991007096471456799848088583048635199229452837726889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40300491378850334955035482357283999240442915243175996147264188634445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8060098275770066991007096471456799848088583048635199229452837726889 + (993987508742213153140744816883622526795200758542517417044647435 : Int) * 5) * (40300491378850334955035482357283999240442915243175996147264188634445 : Int) = (8065068213313778056772800195541217960722559052427911816538060964064 : Int) * 5 * 8060098275770066991007096471456799848088583048635199229452837726889 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH3)) = N3.frac (8065068213313778056772800195541217960722559052427911816538060964064) (40300491378850334955035482357283999240442915243175996147264188634445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40300491378850334955035482357283999240442915243175996147264188634445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40300491378850334955035482357283999240442915243175996147264188634445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8065068213313778056772800195541217960722559052427911816538060964064 : Int) * 40300491378850334955035482357283999240442915243175996147264188634445 = (8065068213313778056772800195541217960722559052427911816538060964064 : Int) * 40300491378850334955035482357283999240442915243175996147264188634445 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH3)) = q11EdgeS004G039082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 2 3 q11EdgeS004G039082P03LogH3 q11EdgeS004G039082P03LogH2 q11EdgeS004G039082P03LogH3_exact hBridge32
theorem q11EdgeS004G039082P03LogH1_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 1 5 = q11EdgeS004G039082P03LogH1 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH1 = N3.frac (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797) (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH2 = N3.frac (8065068213313778056772800195541217960722559052427911816538060964064) (40300491378850334955035482357283999240442915243175996147264188634445) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40300491378850334955035482357283999240442915243175996147264188634445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (8065068213313778056772800195541217960722559052427911816538060964064 : Int) * (808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405 : Int) = (139498203342966760995108494525923786130282996327549691995970118675069658199341831338464 : Int) * 20049957007447207617529 * 40300491378850334955035482357283999240442915243175996147264188634445 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH2) = N3.frac (139498203342966760995108494525923786130282996327549691995970118675069658199341831338464) (808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405 + (139498203342966760995108494525923786130282996327549691995970118675069658199341831338464 : Int) * 3) * (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 : Int) = (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797 : Int) * 3 * 808023119524946051670794361857356245466561396322975194635672637703619590136666388355186405 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH2)) = N3.frac (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797) (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797 : Int) * 2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 = (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797 : Int) * 2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH2)) = q11EdgeS004G039082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 1 4 q11EdgeS004G039082P03LogH2 q11EdgeS004G039082P03LogH1 q11EdgeS004G039082P03LogH2_exact hBridge32
theorem q11EdgeS004G039082P03LogH0_exact : hsum (q11EdgeS004G039082P03LogY ^ 2) 0 6 = q11EdgeS004G039082P03LogH0 := by
  have hBridge1 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt2 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge6 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge8 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P03LogH0 = N3.frac (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244) (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P03LogH1 = N3.frac (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797) (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215) := rfl
  have hInt19 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17296593116557124601 : Int) * (808441614134974951953779687340934016824952245311957843711660548059644799111264413849201797 : Int) * (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) = (4661095219395112920167640123498025113058806599460827372846263452901306210532756637182155735085421625774035999 : Int) * 20049957007447207617529 * 2424069358574838155012383085572068736399684188968925583907017913110858770409999165065559215 := rfl
  have hBridge23 : ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH1) = N3.frac (4661095219395112920167640123498025113058806599460827372846263452901306210532756637182155735085421625774035999) (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 + (4661095219395112920167640123498025113058806599460827372846263452901306210532756637182155735085421625774035999 : Int) * 1) * (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) = (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244 : Int) * 1 * 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH1)) = N3.frac (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244) (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244 : Int) * 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 = (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244 : Int) * 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P03LogY ^ 2) * q11EdgeS004G039082P03LogH1)) = q11EdgeS004G039082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 0 5 q11EdgeS004G039082P03LogH1 q11EdgeS004G039082P03LogH0 q11EdgeS004G039082P03LogH1_exact hBridge32
theorem q11EdgeS004G039082P03LogP0_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P03LogP0 := by
  have hBridge1 : q11EdgeS004G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P03LogP1_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P03LogP1 := by
  have hBridge1 : q11EdgeS004G039082P03LogP1 = N3.frac (17296593116557124601) (20049957007447207617529) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17296593116557124601 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 1 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP0 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17296593116557124601 : Int) * 20049957007447207617529 = (17296593116557124601 : Int) * 20049957007447207617529 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP0 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 0 q11EdgeS004G039082P03LogP0 q11EdgeS004G039082P03LogP1 q11EdgeS004G039082P03LogP0_exact hBridge19
theorem q11EdgeS004G039082P03LogP2_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P03LogP2 := by
  have hBridge1 : q11EdgeS004G039082P03LogP2 = N3.frac (299172133439731304533132081253039409201) (402000776000481385058518693804581964348065841) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP1 = N3.frac (17296593116557124601) (20049957007447207617529) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17296593116557124601 : Int) * (17296593116557124601 : Int) * (402000776000481385058518693804581964348065841 : Int) = (299172133439731304533132081253039409201 : Int) * 20049957007447207617529 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP1 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (299172133439731304533132081253039409201) (402000776000481385058518693804581964348065841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299172133439731304533132081253039409201 : Int) * 402000776000481385058518693804581964348065841 = (299172133439731304533132081253039409201 : Int) * 402000776000481385058518693804581964348065841 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP1 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 1 q11EdgeS004G039082P03LogP1 q11EdgeS004G039082P03LogP2 q11EdgeS004G039082P03LogP1_exact hBridge19
theorem q11EdgeS004G039082P03LogP3_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P03LogP3 := by
  have hBridge1 : q11EdgeS004G039082P03LogP3 = N3.frac (5174658663919366038350401011105304801311122821204382853801) (8060098275770066991007096471456799848088583048635199229452837726889) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP2 = N3.frac (299172133439731304533132081253039409201) (402000776000481385058518693804581964348065841) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (402000776000481385058518693804581964348065841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299172133439731304533132081253039409201 : Int) * (17296593116557124601 : Int) * (8060098275770066991007096471456799848088583048635199229452837726889 : Int) = (5174658663919366038350401011105304801311122821204382853801 : Int) * 402000776000481385058518693804581964348065841 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP2 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (5174658663919366038350401011105304801311122821204382853801) (8060098275770066991007096471456799848088583048635199229452837726889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5174658663919366038350401011105304801311122821204382853801 : Int) * 8060098275770066991007096471456799848088583048635199229452837726889 = (5174658663919366038350401011105304801311122821204382853801 : Int) * 8060098275770066991007096471456799848088583048635199229452837726889 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP2 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 2 q11EdgeS004G039082P03LogP2 q11EdgeS004G039082P03LogP3 q11EdgeS004G039082P03LogP2_exact hBridge19
theorem q11EdgeS004G039082P03LogP4_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P03LogP4 := by
  have hBridge1 : q11EdgeS004G039082P03LogP4 = N3.frac (89503965426880393841463008024812372438941754269888070876708297170791123458401) (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP3 = N3.frac (5174658663919366038350401011105304801311122821204382853801) (8060098275770066991007096471456799848088583048635199229452837726889) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (8060098275770066991007096471456799848088583048635199229452837726889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5174658663919366038350401011105304801311122821204382853801 : Int) * (17296593116557124601 : Int) * (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 : Int) = (89503965426880393841463008024812372438941754269888070876708297170791123458401 : Int) * 8060098275770066991007096471456799848088583048635199229452837726889 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP3 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (89503965426880393841463008024812372438941754269888070876708297170791123458401) (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89503965426880393841463008024812372438941754269888070876708297170791123458401 : Int) * 161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 = (89503965426880393841463008024812372438941754269888070876708297170791123458401 : Int) * 161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP3 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 3 q11EdgeS004G039082P03LogP3 q11EdgeS004G039082P03LogP4 q11EdgeS004G039082P03LogP3_exact hBridge19
theorem q11EdgeS004G039082P03LogP5_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P03LogP5 := by
  have hBridge1 : q11EdgeS004G039082P03LogP5 = N3.frac (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001) (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP4 = N3.frac (89503965426880393841463008024812372438941754269888070876708297170791123458401) (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89503965426880393841463008024812372438941754269888070876708297170791123458401 : Int) * (17296593116557124601 : Int) * (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 : Int) = (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001 : Int) * 161604623904989210334158872371471249093312279264595038927134527540723918027333277671037281 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP4 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001) (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001 : Int) * 3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 = (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001 : Int) * 3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP4 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 4 q11EdgeS004G039082P03LogP4 q11EdgeS004G039082P03LogP5 q11EdgeS004G039082P03LogP4_exact hBridge19
theorem q11EdgeS004G039082P03LogP6_exact : (q11EdgeS004G039082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P03LogP6 := by
  have hBridge1 : q11EdgeS004G039082P03LogP6 = N3.frac (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601) (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321) := rfl
  have hBridge2 : q11EdgeS004G039082P03LogP5 = N3.frac (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001) (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649) := rfl
  have hBridge3 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hInt4 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge8 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge10 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge9.trans hBridge8
  have hInt11 : (3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1548113672307146282499986394064270373921111468324418434526444255386233852539151282478619397223001 : Int) * (17296593116557124601 : Int) * (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 : Int) = (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601 : Int) * 3240165761499708938836985799765588932936921770055849993571658938456368842396986647069640581752701163242148098649 * 20049957007447207617529 := rfl
  have hBridge15 : (q11EdgeS004G039082P03LogP5 * (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601) (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601 : Int) * 64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 = (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601 : Int) * 64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 := rfl
  have hBridge19 : (q11EdgeS004G039082P03LogP5 * (q11EdgeS004G039082P03LogY ^ 2)) = q11EdgeS004G039082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03LogY ^ 2) 5 q11EdgeS004G039082P03LogP5 q11EdgeS004G039082P03LogP6 q11EdgeS004G039082P03LogP5_exact hBridge19
def q11EdgeS004G039082P03LogPositive : QI := ⟨((826730197411 : Rat) / 1099511627776), ((206682549353 : Rat) / 274877906944)⟩
theorem q11EdgeS004G039082P03LogPositive_exact : logPos q11EdgeS004G039082P03LogArgument q11EdgeS004G039082P03LogK = q11EdgeS004G039082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P03LogArgument q11EdgeS004G039082P03LogK q11EdgeS004G039082P03LogDown q11EdgeS004G039082P03LogUp q11EdgeS004G039082P03LogY q11EdgeS004G039082P03LogH0 q11EdgeS004G039082P03LogP6 q11EdgeS004G039082P03LogPositive
    q11EdgeS004G039082P03LogDown_exact q11EdgeS004G039082P03LogUp_exact q11EdgeS004G039082P03LogY_exact q11EdgeS004G039082P03LogH0_exact q11EdgeS004G039082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03LogDown = N3.frac (72878394037) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G039082P03LogUp = N3.frac (1166054304593) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P03LogY = N3.frac (4158917301) (141597870773) := rfl
  have hBridge7 : q11EdgeS004G039082P03LogH0 = N3.frac (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244) (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245) := rfl
  have hBridge8 : q11EdgeS004G039082P03LogP6 = N3.frac (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601) (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (72878394037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72878394036 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (141597870773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141597870772 rfl
  have hInt15 : (0 : Int) * 141597870773 ≤ (4158917301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4158917301 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4158917301 : Int) * (16205489902717939807105096638951442689797667656878710795231140955734745518195465991985385064498591237836514529244 : Int) * (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) = (67397292327594446786845989137012105501509496207641001984862260414774908302455333813825145283890191989165286085210742050444 : Int) * 141597870773 * 16200828807498544694184928998827944664684608850279249967858294692281844211984933235348202908763505816210740493245 := rfl
  have hBridge21 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0) = N3.frac (67397292327594446786845989137012105501509496207641001984862260414774908302455333813825145283890191989165286085210742050444) (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (67397292327594446786845989137012105501509496207641001984862260414774908302455333813825145283890191989165286085210742050444 : Int) * (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) = (134794584655188893573691978274024211003018992415282003969724520829549816604910667627650290567780383978330572170421484100888 : Int) * 1 * 2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) = N3.frac (134794584655188893573691978274024211003018992415282003969724520829549816604910667627650290567780383978330572170421484100888) (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9198931759229848829552601951027933708213419350507994486758558747797697077456219127507909817894165476124946063869492981967989503874980382523232133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4158917301 : Int) * (26777092288075758439481019555752160413425127950515707981600358186563868254725640828990827178320967736169840940147601 : Int) * (9198931759229848829552601951027933708213419350507994486758558747797697077456219127507909817894165476124946063869492981967989503874980382523232133 : Int) = (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 141597870773 * 64965184215071606877294480735333801983041061405918422501578718338611645794597171047024200283128966963035917146513072744055996553618321 := rfl
  have hBridge31 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) = N3.frac (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901) (9198931759229848829552601951027933708213419350507994486758558747797697077456219127507909817894165476124946063869492981967989503874980382523232133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (141597870773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4158917301 : Int) * (4158917301 : Int) * (20049957007447207617529 : Int) = (17296593116557124601 : Int) * 141597870773 * 141597870773 := rfl
  have hBridge36 : (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) = N3.frac (17296593116557124601) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082P03LogY ^ 2) = (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogY) := pow_two q11EdgeS004G039082P03LogY
  have hBridge38 : (q11EdgeS004G039082P03LogY ^ 2) = N3.frac (17296593116557124601) (20049957007447207617529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20049957007447207617529 - (17296593116557124601 : Int) * 1) * (20049957007447207617529 : Int) = (20032660414330650492928 : Int) * 1 * 20049957007447207617529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2)) = N3.frac (20032660414330650492928) (20049957007447207617529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9198931759229848829552601951027933708213419350507994486758558747797697077456219127507909817894165476124946063869492981967989503874980382523232133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20049957007447207617529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9190996072400830941059895419252439050430616687329628187946834914822949987507103016904582606295530967816391381082137648516348645322635867120992256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20032660414330650492928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 20049957007447207617529 * (9190996072400830941059895419252439050430616687329628187946834914822949987507103016904582606295530967816391381082137648516348645322635867120992256 : Int) = (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 9198931759229848829552601951027933708213419350507994486758558747797697077456219127507909817894165476124946063869492981967989503874980382523232133 * (20032660414330650492928 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))) = N3.frac (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901) (9190996072400830941059895419252439050430616687329628187946834914822949987507103016904582606295530967816391381082137648516348645322635867120992256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9190996072400830941059895419252439050430616687329628187946834914822949987507103016904582606295530967816391381082137648516348645322635867120992256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * (4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 : Int) = (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 1 * 9190996072400830941059895419252439050430616687329628187946834914822949987507103016904582606295530967816391381082137648516348645322635867120992256 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2)))) = N3.frac (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901) (4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G039082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G039082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1166054304593 : Int) * 68719476736 - (72878394037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1166054304592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (72878394037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1166054304592 : Int) = (1 : Int) * 1099511627776 * (72878394037 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) / q11EdgeS004G039082P03LogDown) = N3.frac (1) (1166054304592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((134794584655188893573691978274024211003018992415282003969724520829549816604910667627650290567780383978330572170421484100888 : Int) * 4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 - (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385) * (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) = (1350147070044072141366392196849482781310181819479385310296969688892286810086698933210256202554314198193521182329727897555738006391566149578535527 : Int) * 2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 * 4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) = N3.frac (1350147070044072141366392196849482781310181819479385310296969688892286810086698933210256202554314198193521182329727897555738006391566149578535527) (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1350147070044072141366392196849482781310181819479385310296969688892286810086698933210256202554314198193521182329727897555738006391566149578535527 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) * (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Int) = (1647656403098057697441550401456172318199849222469456901817216559854373505945830066191765624746907688443517278772243251606856101953769525165895662845927282753463 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogK : Rat) * L2.lo)) = N3.frac (1647656403098057697441550401456172318199849222469456901817216559854373505945830066191765624746907688443517278772243251606856101953769525165895662845927282753463) (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((134794584655188893573691978274024211003018992415282003969724520829549816604910667627650290567780383978330572170421484100888 : Int) * 4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 + (111363712387351947772654373691536994011521077301538449796941519329897457426063142652001933522220084849019554960397963292544901 : Int) * 2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385) * (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) = (1350147070044072142480029320723002259036725556394755250412180461907671308056114126509230776814945624713540517551928746045933555995545782503984537 : Int) * 2294002863899674624992762380940219577091206060783893341912163215413876377222760594081867631132877605782242320897143789428385 * 4595498036200415470529947709626219525215308343664814093973417457411474993753551508452291303147765483908195690541068824258174322661317933560496128 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) = N3.frac (1350147070044072142480029320723002259036725556394755250412180461907671308056114126509230776814945624713540517551928746045933555995545782503984537) (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1166054304592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1350147070044072142480029320723002259036725556394755250412180461907671308056114126509230776814945624713540517551928746045933555995545782503984537 : Int) * 1166054304592 + (1 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) * (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) = (1350147070063777477034788203801772216362400230024086612092708081961801082285747730798748208931783929958173919046339768577534295906354630722178457 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 * 1166054304592 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) / q11EdgeS004G039082P03LogDown)) = N3.frac (1350147070063777477034788203801772216362400230024086612092708081961801082285747730798748208931783929958173919046339768577534295906354630722178457) (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1350147070063777477034788203801772216362400230024086612092708081961801082285747730798748208931783929958173919046339768577534295906354630722178457 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640) * (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Int) = (1647656403099936944696053031416546340913021004876533966276236691422122371327921195959712762707936501739541047505492028847736807593369690081451025701200204283977 : Int) * 22977490181002077352649738548131097626076541718324070469867087287057374968767757542261456515738827419540978452705344121290871613306589667802480640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) / q11EdgeS004G039082P03LogDown)) + ((q11EdgeS004G039082P03LogK : Rat) * L2.hi)) = N3.frac (1647656403099936944696053031416546340913021004876533966276236691422122371327921195959712762707936501739541047505492028847736807593369690081451025701200204283977) (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (826730197411 : Int) * 2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 ≤ (1647656403098057697441550401456172318199849222469456901817216559854373505945830066191765624746907688443517278772243251606856101953769525165895662845927282753463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995624982380601106539255107523306447521262357294592920202461516465823569450296155867462537548689138339311754896209739468296500427491199991352388714430988288 rfl
  have hInt114 : (1647656403098057697441550401456172318199849222469456901817216559854373505945830066191765624746907688443517278772243251606856101953769525165895662845927282753463 : Int) * 1099511627776 < ((826730197411 : Int)+1) * 2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2189308599127467168883403157090648082758081547388882171555342209261558370076766815647326251197919929210829318149406780343355610713412008064008647611285569011711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogK : Rat) * L2.lo))) = N3.frac (826730197411) 1099511627776 := root129_rdn_cert (826730197411 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((826730197412 : Int)-1) * 2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 < (1647656403099936944696053031416546340913021004876533966276236691422122371327921195959712762707936501739541047505492028847736807593369690081451025701200204283977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2068249832774146214110367346252225736764103867970196298929440261756580113495857105607099621286234397418875908637262919367748828600750087247448409139279824945151 rfl
  have hInt118 : (1647656403099936944696053031416546340913021004876533966276236691422122371327921195959712762707936501739541047505492028847736807593369690081451025701200204283977 : Int) * 1099511627776 ≤ (826730197412 : Int) * 2191304224109847769989942412198171389205602809746176764475544670778024193646217111803193713735468618349168629904302990082823907213839499264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123054391335701555879575065945945652441498941775980465546104409021444080150360006196094092449234220930292721267040070715075078613089412016551590860720175054848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) / q11EdgeS004G039082P03LogDown)) + ((q11EdgeS004G039082P03LogK : Rat) * L2.hi))) = N3.frac (826730197412) 1099511627776 := root129_rup_cert (826730197412 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082P03LogPositive.lo = N3.frac (826730197411) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G039082P03LogPositive.hi = N3.frac (206682549353) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (826730197411 : Int) * 1099511627776 = (826730197411 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogK : Rat) * L2.lo))) = q11EdgeS004G039082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (826730197412 : Int) * 274877906944 = (206682549353 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P03LogY * q11EdgeS004G039082P03LogP6) / ((1 : Rat) - (q11EdgeS004G039082P03LogY ^ 2))))) + ((q11EdgeS004G039082P03LogUp - q11EdgeS004G039082P03LogDown) / q11EdgeS004G039082P03LogDown)) + ((q11EdgeS004G039082P03LogK : Rat) * L2.hi))) = q11EdgeS004G039082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082P03LogValue : QI := ⟨((826730197411 : Rat) / 1099511627776), ((206682549353 : Rat) / 274877906944)⟩
theorem q11EdgeS004G039082P03LogValue_exact : logI q11EdgeS004G039082P03LogArgument = q11EdgeS004G039082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P03LogArgument q11EdgeS004G039082P03LogK q11EdgeS004G039082P03LogPositive q11EdgeS004G039082P03LogValue q11EdgeS004G039082P03LogK_exact q11EdgeS004G039082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03LogArgument = N3.frac (6821947536408715370245869758665551808064881) (3216321320034936152694499240160054251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3216321320034936152694499240160054251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3216321320034936152694499240160054251562499 rfl
  have hInt7 : (0 : Int) * 3216321320034936152694499240160054251562500 < (6821947536408715370245869758665551808064881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6821947536408715370245869758665551808064880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P03LogPositive.lo = N3.frac (826730197411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082P03LogPositive.hi = N3.frac (206682549353) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G039082P03LogValue.lo = N3.frac (826730197411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082P03LogValue.hi = N3.frac (206682549353) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (826730197411 : Int) * 1099511627776 = (826730197411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082P03LogPositive.lo = q11EdgeS004G039082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (206682549353 : Int) * 274877906944 = (206682549353 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G039082P03LogPositive.hi = q11EdgeS004G039082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P03AtanMagnitude : Rat := ((1805498159106398752359 : Rat) / 1887358983837500000000)
def q11EdgeS004G039082P03AtanReduced : Rat := ((1805498159106398752359 : Rat) / 1887358983837500000000)
def q11EdgeS004G039082P03AtanRatio : Rat := ((1559915684913095009436 : Rat) / 12965930412669196257077)
def q11EdgeS004G039082P03AtanDown : Rat := ((132280937759 : Rat) / 1099511627776)
def q11EdgeS004G039082P03AtanUp : Rat := ((4133779305 : Rat) / 34359738368)
def q11EdgeS004G039082P03AtanIndex : Nat := 3
theorem q11EdgeS004G039082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P03AtanArgument = q11EdgeS004G039082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P03AtanArgument = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt5 : (0 : Int) * 1887358983837500000000 ≤ (1805498159106398752359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1805498159106398752359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P03AtanMagnitude = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hInt8 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1805498159106398752359 : Int) * 1887358983837500000000 = (1805498159106398752359 : Int) * 1887358983837500000000 := rfl
  have hBridge11 : q11EdgeS004G039082P03AtanArgument = q11EdgeS004G039082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P03AtanMagnitude = q11EdgeS004G039082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P03AtanMagnitude = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1805498159106398752359 : Int) * 1 ≤ (1 : Int) * 1887358983837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81860824731101247641 rfl
  have hBridge6 : q11EdgeS004G039082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P03AtanReduced = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hInt8 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1805498159106398752359 : Int) * 1887358983837500000000 = (1805498159106398752359 : Int) * 1887358983837500000000 := rfl
  have hBridge11 : q11EdgeS004G039082P03AtanMagnitude = q11EdgeS004G039082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P03AtanIndex_exact : atIdx q11EdgeS004G039082P03AtanReduced = q11EdgeS004G039082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P03AtanReduced = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt12 : (1 : Int) * 1887358983837500000000 ≤ (1805498159106398752359 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12556626289013690018872 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt24 : (3 : Int) * 1887358983837500000000 ≤ (1805498159106398752359 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8781908321338690018872 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt36 : (5 : Int) * 1887358983837500000000 ≤ (1805498159106398752359 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5007190353663690018872 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P03AtanIndex]
theorem q11EdgeS004G039082P03AtanRatio_exact : (q11EdgeS004G039082P03AtanReduced - (q11EdgeS004G039082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P03AtanReduced * ((q11EdgeS004G039082P03AtanIndex : Rat) / 4)) = q11EdgeS004G039082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P03AtanReduced = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1805498159106398752359 : Int) * 4 - (3 : Int) * 1887358983837500000000) * (1887358983837500000000 : Int) = (389978921228273752359 : Int) * 1887358983837500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P03AtanReduced - ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (389978921228273752359) (1887358983837500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1805498159106398752359 : Int) * (3 : Int) * (7549435935350000000000 : Int) = (5416494477319196257077 : Int) * 1887358983837500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P03AtanReduced * ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5416494477319196257077) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7549435935350000000000 + (5416494477319196257077 : Int) * 1) * (7549435935350000000000 : Int) = (12965930412669196257077 : Int) * 1 * 7549435935350000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P03AtanReduced * ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12965930412669196257077) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12965930412669196257077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12965930412669196257077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (389978921228273752359 : Int) * 7549435935350000000000 * (12965930412669196257077 : Int) = (1559915684913095009436 : Int) * 1887358983837500000000 * (12965930412669196257077 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P03AtanReduced - ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P03AtanReduced * ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1559915684913095009436) (12965930412669196257077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P03AtanRatio = N3.frac (1559915684913095009436) (12965930412669196257077) := rfl
  have hInt35 : (12965930412669196257077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12965930412669196257077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1559915684913095009436 : Int) * 12965930412669196257077 = (1559915684913095009436 : Int) * 12965930412669196257077 := rfl
  have hBridge38 : ((q11EdgeS004G039082P03AtanReduced - ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P03AtanReduced * ((q11EdgeS004G039082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P03AtanDown_exact : rdn q11EdgeS004G039082P03AtanRatio = q11EdgeS004G039082P03AtanDown := by
  have hBridge1 : q11EdgeS004G039082P03AtanRatio = N3.frac (1559915684913095009436) (12965930412669196257077) := rfl
  have hInt2 : 0 < (12965930412669196257077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132280937759 : Int) * 12965930412669196257077 ≤ (1559915684913095009436 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6291883784160039423893 rfl
  have hInt4 : (1559915684913095009436 : Int) * 1099511627776 < ((132280937759 : Int)+1) * 12965930412669196257077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6674046628509156833183 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P03AtanRatio) = N3.frac (132280937759) 1099511627776 := root129_rdn_cert (132280937759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132280937759 : Int) * 1099511627776 = (132280937759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P03AtanRatio) = q11EdgeS004G039082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P03AtanUp_exact : rup q11EdgeS004G039082P03AtanRatio = q11EdgeS004G039082P03AtanUp := by
  have hBridge1 : q11EdgeS004G039082P03AtanRatio = N3.frac (1559915684913095009436) (12965930412669196257077) := rfl
  have hInt2 : 0 < (12965930412669196257077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132280937760 : Int)-1) * 12965930412669196257077 < (1559915684913095009436 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6291883784160039423892 rfl
  have hInt4 : (1559915684913095009436 : Int) * 1099511627776 ≤ (132280937760 : Int) * 12965930412669196257077 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6674046628509156833184 rfl
  have hBridge5 : (rup q11EdgeS004G039082P03AtanRatio) = N3.frac (132280937760) 1099511627776 := root129_rup_cert (132280937760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P03AtanUp = N3.frac (4133779305) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132280937760 : Int) * 34359738368 = (4133779305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P03AtanRatio) = q11EdgeS004G039082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P03AtanH0 : Rat := ((8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G039082P03AtanH1 : Rat := ((2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G039082P03AtanH2 : Rat := ((1211906850170497807561174015672558916992968763412643661559668530008123871493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G039082P03AtanH3 : Rat := ((143079087666623490363131397863528084868938329816255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G039082P03AtanH4 : Rat := ((13140699797311317034289207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G039082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P03AtanP1 : Rat := ((17498246494400431942081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G039082P03AtanP2 : Rat := ((306188630378797005689369284368266761338610561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G039082P03AtanP3 : Rat := ((5357764128151054304647407292940974610205651210300323088191366917441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G039082P03AtanP4 : Rat := ((93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G039082P03AtanP5 : Rat := ((1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G039082P03AtanP6 : Rat := ((28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G039082P03AtanH6_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 6 0 = q11EdgeS004G039082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P03AtanH5_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 5 1 = q11EdgeS004G039082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17498246494400431942081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH6)) = q11EdgeS004G039082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 5 0 q11EdgeS004G039082P03AtanH6 q11EdgeS004G039082P03AtanH5 q11EdgeS004G039082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d99dd01e06c2e9da : q11EdgeS004G039082P03AtanH4 = N3.frac (13140699797311317034289207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanH4_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 4 2 = q11EdgeS004G039082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH4 = N3.frac (13140699797311317034289207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d99dd01e06c2e9da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17498246494400431942081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17498246494400431942081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH5) = N3.frac (-17498246494400431942081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17498246494400431942081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13140699797311317034289207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH5)) = N3.frac (13140699797311317034289207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13140699797311317034289207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13140699797311317034289207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH5)) = q11EdgeS004G039082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 4 1 q11EdgeS004G039082P03AtanH5 q11EdgeS004G039082P03AtanH4 q11EdgeS004G039082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90e254cb94c818a0 : q11EdgeS004G039082P03AtanH3 = N3.frac (143079087666623490363131397863528084868938329816255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanH3_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 3 3 = q11EdgeS004G039082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH3 = N3.frac (143079087666623490363131397863528084868938329816255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90e254cb94c818a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH4 = N3.frac (13140699797311317034289207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d99dd01e06c2e9da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17498246494400431942081 : Int) * (13140699797311317034289207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-229939204162271219861914367911990582428427419767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH4) = N3.frac (-229939204162271219861914367911990582428427419767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-229939204162271219861914367911990582428427419767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143079087666623490363131397863528084868938329816255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH4)) = N3.frac (143079087666623490363131397863528084868938329816255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143079087666623490363131397863528084868938329816255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143079087666623490363131397863528084868938329816255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH4)) = q11EdgeS004G039082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 3 2 q11EdgeS004G039082P03AtanH4 q11EdgeS004G039082P03AtanH3 q11EdgeS004G039082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a571c37dc65d1a3 : q11EdgeS004G039082P03AtanH2 = N3.frac (1211906850170497807561174015672558916992968763412643661559668530008123871493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanH2_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 2 4 = q11EdgeS004G039082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH2 = N3.frac (1211906850170497807561174015672558916992968763412643661559668530008123871493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a571c37dc65d1a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH3 = N3.frac (143079087666623490363131397863528084868938329816255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_90e254cb94c818a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17498246494400431942081 : Int) * (143079087666623490363131397863528084868938329816255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2503633144184506568010230468456722895095515424432055283720913497532326655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH3) = N3.frac (-2503633144184506568010230468456722895095515424432055283720913497532326655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2503633144184506568010230468456722895095515424432055283720913497532326655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211906850170497807561174015672558916992968763412643661559668530008123871493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH3)) = N3.frac (1211906850170497807561174015672558916992968763412643661559668530008123871493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211906850170497807561174015672558916992968763412643661559668530008123871493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211906850170497807561174015672558916992968763412643661559668530008123871493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH3)) = q11EdgeS004G039082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 2 3 q11EdgeS004G039082P03AtanH3 q11EdgeS004G039082P03AtanH2 q11EdgeS004G039082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cd903b9fda74dbb : q11EdgeS004G039082P03AtanH1 = N3.frac (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanH1_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 1 5 = q11EdgeS004G039082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH1 = N3.frac (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cd903b9fda74dbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH2 = N3.frac (1211906850170497807561174015672558916992968763412643661559668530008123871493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a571c37dc65d1a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17498246494400431942081 : Int) * (1211906850170497807561174015672558916992968763412643661559668530008123871493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21206244792535782777027039833318528638588808985547195980712886345605540280803865264111158462996933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH2) = N3.frac (-21206244792535782777027039833318528638588808985547195980712886345605540280803865264111158462996933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21206244792535782777027039833318528638588808985547195980712886345605540280803865264111158462996933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH2)) = N3.frac (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH2)) = q11EdgeS004G039082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 1 4 q11EdgeS004G039082P03AtanH2 q11EdgeS004G039082P03AtanH1 q11EdgeS004G039082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_946d6e0391b52b29 : q11EdgeS004G039082P03AtanH0 = N3.frac (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanH0_exact : hsum (-q11EdgeS004G039082P03AtanDown ^ 2) 0 6 = q11EdgeS004G039082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge8 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (-17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P03AtanH0 = N3.frac (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_946d6e0391b52b29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P03AtanH1 = N3.frac (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cd903b9fda74dbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17498246494400431942081 : Int) * (2445858781696115362389223030792514163727534914336386753308120170689058242995835970012410051948748347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42798239852612561995357205451684100689335579097187386254584309995441987776000035623088487541070729465354208817266348490107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH1) = N3.frac (-42798239852612561995357205451684100689335579097187386254584309995441987776000035623088487541070729465354208817266348490107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42798239852612561995357205451684100689335579097187386254584309995441987776000035623088487541070729465354208817266348490107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH1)) = N3.frac (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P03AtanDown ^ 2)) * q11EdgeS004G039082P03AtanH1)) = q11EdgeS004G039082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P03AtanDown ^ 2) 0 5 q11EdgeS004G039082P03AtanH1 q11EdgeS004G039082P03AtanH0 q11EdgeS004G039082P03AtanH1_exact hBridge33
theorem q11EdgeS004G039082P03AtanP0_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d103834c5fecff52 : q11EdgeS004G039082P03AtanP1 = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP1_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP1 = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d103834c5fecff52
  have hBridge2 : q11EdgeS004G039082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP0 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17498246494400431942081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17498246494400431942081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP0 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 0 q11EdgeS004G039082P03AtanP0 q11EdgeS004G039082P03AtanP1 q11EdgeS004G039082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32c84f4da256d49b : q11EdgeS004G039082P03AtanP2 = N3.frac (306188630378797005689369284368266761338610561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP2_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP2 = N3.frac (306188630378797005689369284368266761338610561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32c84f4da256d49b
  have hBridge2 : q11EdgeS004G039082P03AtanP1 = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d103834c5fecff52
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17498246494400431942081 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (306188630378797005689369284368266761338610561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP1 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (306188630378797005689369284368266761338610561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306188630378797005689369284368266761338610561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (306188630378797005689369284368266761338610561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP1 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 1 q11EdgeS004G039082P03AtanP1 q11EdgeS004G039082P03AtanP2 q11EdgeS004G039082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15ab143ca6d7ea71 : q11EdgeS004G039082P03AtanP3 = N3.frac (5357764128151054304647407292940974610205651210300323088191366917441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP3_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP3 = N3.frac (5357764128151054304647407292940974610205651210300323088191366917441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15ab143ca6d7ea71
  have hBridge2 : q11EdgeS004G039082P03AtanP2 = N3.frac (306188630378797005689369284368266761338610561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32c84f4da256d49b
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306188630378797005689369284368266761338610561 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5357764128151054304647407292940974610205651210300323088191366917441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP2 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (5357764128151054304647407292940974610205651210300323088191366917441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5357764128151054304647407292940974610205651210300323088191366917441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5357764128151054304647407292940974610205651210300323088191366917441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP2 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 2 q11EdgeS004G039082P03AtanP2 q11EdgeS004G039082P03AtanP3 q11EdgeS004G039082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_484212486fc2574d : q11EdgeS004G039082P03AtanP4 = N3.frac (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP4_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP4 = N3.frac (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_484212486fc2574d
  have hBridge2 : q11EdgeS004G039082P03AtanP3 = N3.frac (5357764128151054304647407292940974610205651210300323088191366917441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15ab143ca6d7ea71
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5357764128151054304647407292940974610205651210300323088191366917441 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP3 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP3 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 3 q11EdgeS004G039082P03AtanP3 q11EdgeS004G039082P03AtanP4 q11EdgeS004G039082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_add4ee4b26f515fe : q11EdgeS004G039082P03AtanP5 = N3.frac (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP5_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP5 = N3.frac (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_add4ee4b26f515fe
  have hBridge2 : q11EdgeS004G039082P03AtanP4 = N3.frac (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_484212486fc2574d
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93751477373243572583747545008832096248227810254890046041953705489645798194382954020734721 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP4 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP4 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 4 q11EdgeS004G039082P03AtanP4 q11EdgeS004G039082P03AtanP5 q11EdgeS004G039082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c8a9cdf2e41df80 : q11EdgeS004G039082P03AtanP6 = N3.frac (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanP6_exact : (q11EdgeS004G039082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P03AtanP6 = N3.frac (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6c8a9cdf2e41df80
  have hBridge2 : q11EdgeS004G039082P03AtanP5 = N3.frac (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_add4ee4b26f515fe
  have hBridge3 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132280937759 : Int) * (132280937759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17498246494400431942081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P03AtanDown ^ 2) = (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanDown) := pow_two q11EdgeS004G039082P03AtanDown
  have hBridge10 : (q11EdgeS004G039082P03AtanDown ^ 2) = N3.frac (17498246494400431942081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1640486460291220759529125853107864143675125429104251170423994592758198171049406233694462704466282705872537694401 : Int) * (17498246494400431942081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P03AtanP5 * (q11EdgeS004G039082P03AtanDown ^ 2)) = N3.frac (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P03AtanP5 * (q11EdgeS004G039082P03AtanDown ^ 2)) = q11EdgeS004G039082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P03AtanDown ^ 2) 5 q11EdgeS004G039082P03AtanP5 q11EdgeS004G039082P03AtanP6 q11EdgeS004G039082P03AtanP5_exact hBridge19
def q11EdgeS004G039082P03AtanSeries : QI := ⟨((18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201 : Rat) / (45045 * 2 ^ 520)), ((18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G039082P03AtanShifted : QI := ⟨((11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G039082P03AtanPositive : QI := ⟨((11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G039082P03AtanValue : QI := ⟨((839185154639 : Rat) / 1099511627776), ((419592577321 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a37ae26c02338a68 : q11EdgeS004G039082P03AtanSeries.lo = N3.frac (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e3de54a81990c46 : q11EdgeS004G039082P03AtanSeries.hi = N3.frac (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanSeries_exact : atser q11EdgeS004G039082P03AtanRatio = q11EdgeS004G039082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P03AtanRatio q11EdgeS004G039082P03AtanDown q11EdgeS004G039082P03AtanUp q11EdgeS004G039082P03AtanH0 q11EdgeS004G039082P03AtanP6 q11EdgeS004G039082P03AtanSeries
    q11EdgeS004G039082P03AtanDown_exact q11EdgeS004G039082P03AtanUp_exact q11EdgeS004G039082P03AtanH0_exact q11EdgeS004G039082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03AtanDown = N3.frac (132280937759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P03AtanUp = N3.frac (4133779305) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G039082P03AtanH0 = N3.frac (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_946d6e0391b52b29
  have hBridge7 : q11EdgeS004G039082P03AtanP6 = N3.frac (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6c8a9cdf2e41df80
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132280937759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132280937759 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (132280937759 : Int) * (8904697587718525701162402725538752043863094993056072085703650360417902022512354703768632661574606856460050282068303716057733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1177921747363711741086705628887883618856788106693554808765981887045538414669317009377749379842285080514286558432287677650541387823640347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) = N3.frac (1177921747363711741086705628887883618856788106693554808765981887045538414669317009377749379842285080514286558432287677650541387823640347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132280937759 : Int) * (28705636452902227053662542367601994508335823783459443091674543652592196399302492921593452653601070939572223058430465652706870509988481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) = N3.frac (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat)) = N3.frac (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1177921747363711741086705628887883618856788106693554808765981887045538414669317009377749379842285080514286558432287677650541387823640347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) - ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat))) = N3.frac (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1177921747363711741086705628887883618856788106693554808765981887045538414669317009377749379842285080514286558432287677650541387823640347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3797208508958841031798020719918459933641430912569790485310602839993276850905236977174841577572916652173296888477505047235104847803458842967954079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18512260180369585253492636172811735254131187195262526047445124338279495649286956357189174306121113917800709981085386422568683168992579140801372203977479468763671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) + ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat))) = N3.frac (18512260180369585253492636172811735254131187195262526047445124338279495649286956357189174306121113917800709981085386422568683168992579140801372203977479468763671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4133779305 : Int) * 1099511627776 - (132280937759 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G039082P03AtanUp - q11EdgeS004G039082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18512260180369585253492636172811735254131187195262526047445124338279495649286956357189174306121113917800709981085386422568683168992579140801372203977479468763671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) + ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P03AtanUp - q11EdgeS004G039082P03AtanDown)) = N3.frac (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P03AtanSeries.lo = N3.frac (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a37ae26c02338a68
  have hBridge52 : q11EdgeS004G039082P03AtanSeries.hi = N3.frac (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3de54a81990c46
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) - ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat))) = q11EdgeS004G039082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanH0) + ((q11EdgeS004G039082P03AtanDown * q11EdgeS004G039082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P03AtanUp - q11EdgeS004G039082P03AtanDown)) = q11EdgeS004G039082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b75f17d0f83e8c32 : q11EdgeS004G039082P03AtanShifted.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5204a5dfcbcf625d : q11EdgeS004G039082P03AtanShifted.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanShifted_exact : atanS q11EdgeS004G039082P03AtanReduced = q11EdgeS004G039082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P03AtanReduced q11EdgeS004G039082P03AtanRatio q11EdgeS004G039082P03AtanIndex q11EdgeS004G039082P03AtanSeries q11EdgeS004G039082P03AtanShifted
    q11EdgeS004G039082P03AtanIndex_exact q11EdgeS004G039082P03AtanRatio_exact q11EdgeS004G039082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P03AtanSeries.lo = N3.frac (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a37ae26c02338a68
  have hBridge9 : q11EdgeS004G039082P03AtanSeries.hi = N3.frac (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e3de54a81990c46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18512260180343270598525551404461374970542152267922390931221015690216293171605802948612401013869292265668129668685825475131534059015239864206094234195711546996201 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P03AtanSeries.lo) = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18512260180510204416941620042874319301347220371504971650781467963769946374533281227164310648479433106213204976926280826681046930320904594865845744789101309741591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P03AtanSeries.hi) = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P03AtanShifted.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b75f17d0f83e8c32
  have hBridge21 : q11EdgeS004G039082P03AtanShifted.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5204a5dfcbcf625d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P03AtanSeries.lo) = q11EdgeS004G039082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P03AtanSeries.hi) = q11EdgeS004G039082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_33a0e53f2ed5beac : q11EdgeS004G039082P03AtanPositive.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd2788faf6deeed0 : q11EdgeS004G039082P03AtanPositive.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P03AtanPositive_exact : atanP q11EdgeS004G039082P03AtanMagnitude = q11EdgeS004G039082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P03AtanMagnitude q11EdgeS004G039082P03AtanReduced q11EdgeS004G039082P03AtanShifted q11EdgeS004G039082P03AtanPositive
    q11EdgeS004G039082P03AtanReduced_exact q11EdgeS004G039082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03AtanMagnitude = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hInt5 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1805498159106398752359 : Int) * 1 ≤ (1 : Int) * 1887358983837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81860824731101247641 rfl
  have hBridge8 : q11EdgeS004G039082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P03AtanShifted.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b75f17d0f83e8c32
  have hBridge10 : q11EdgeS004G039082P03AtanShifted.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5204a5dfcbcf625d
  have hBridge11 : q11EdgeS004G039082P03AtanPositive.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a0e53f2ed5beac
  have hBridge12 : q11EdgeS004G039082P03AtanPositive.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2788faf6deeed0
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P03AtanShifted.lo = q11EdgeS004G039082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P03AtanShifted.hi = q11EdgeS004G039082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P03AtanValue_exact : atanI q11EdgeS004G039082P03AtanArgument = q11EdgeS004G039082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P03AtanArgument q11EdgeS004G039082P03AtanMagnitude q11EdgeS004G039082P03AtanPositive q11EdgeS004G039082P03AtanValue
    q11EdgeS004G039082P03AtanMagnitude_exact q11EdgeS004G039082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03AtanArgument = N3.frac (1805498159106398752359) (1887358983837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1887358983837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887358983837499999999 rfl
  have hInt7 : (0 : Int) * 1887358983837500000000 ≤ (1805498159106398752359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1805498159106398752359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P03AtanPositive.lo = N3.frac (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33a0e53f2ed5beac
  have hBridge10 : q11EdgeS004G039082P03AtanPositive.hi = N3.frac (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd2788faf6deeed0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (839185154639 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14185801200406076348201499816216709043668347884978430053647399803208329972313289042825419702508642673708714529613379847155019813673531377605552533187247224951779390051355459584 rfl
  have hInt13 : (11253882830074084465838527538884551674080817140713546211675287748002168895886834573335070578120172596904100337553458942233572854089118123857644556262696841820840521825586419609 : Int) * 1099511627776 < ((839185154639 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 559186792862094705272913173143211337491516211422555290580086164380704713591567489646270428373392602177454539039214492705999318437409375403165819339096967048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P03AtanPositive.lo) = N3.frac (839185154639) 1099511627776 := root129_rdn_cert (839185154639 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((839185154642 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2200104788026778850517687784418434025866639978181380220084760738360489723052313585686117331765555779734728555771847015212807508745603176343121472544876390257545094519718936575 rfl
  have hInt17 : (11253882830090004515369575459465724234592477522443615505488650168093905765604486425161873407000312381619657975506955203998479644582032262488024480137371961302466908329968232551 : Int) * 1099511627776 ≤ (839185154642 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12544883205241392202956725204941486355293224118219605124142725229228544962852542946785572799116479496151440512880747324648211623365337576665596879981467801742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G039082P03AtanPositive.hi) = N3.frac (839185154642) 1099511627776 := root129_rup_cert (839185154642 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P03AtanValue.lo = N3.frac (839185154639) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082P03AtanValue.hi = N3.frac (419592577321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (839185154639 : Int) * 1099511627776 = (839185154639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P03AtanPositive.lo) = q11EdgeS004G039082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (839185154642 : Int) * 549755813888 = (419592577321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P03AtanPositive.hi) = q11EdgeS004G039082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P03 : EV := ⟨⟨((192374997421 : Rat) / 1099511627776), ((192374997425 : Rat) / 1099511627776)⟩, ⟨((826730197411 : Rat) / 2199023255552), ((206682549353 : Rat) / 549755813888)⟩, ⟨((839185154639 : Rat) / 1099511627776), ((419592577321 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G039082P03AtU_exact : edge q11EdgeS004G039082P03U q11EdgeS004G039082Y = q11EdgeS004G039082P03 := by
  refine q11Edge082_exact q11EdgeS004G039082P03U q11EdgeS004G039082Y q11EdgeS004G039082P03LogArgument q11EdgeS004G039082P03AtanArgument q11EdgeS004G039082P03LogValue q11EdgeS004G039082P03AtanValue q11EdgeS004G039082P03
    q11EdgeS004G039082P03LogArgument_exact q11EdgeS004G039082P03AtanArgument_exact q11EdgeS004G039082P03LogValue_exact q11EdgeS004G039082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P03U = N3.frac (1805498159106398752359) (1793410527468525861250) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (1793410527468525861250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1793410527468525861249 rfl
  have hInt18 : (0 : Int) * 1793410527468525861250 ≤ (1805498159106398752359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1805498159106398752359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P03LogValue.lo = N3.frac (826730197411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082P03LogValue.hi = N3.frac (206682549353) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (826730197411 : Int) * (2199023255552 : Int) = (826730197411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) = N3.frac (826730197411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (206682549353 : Int) * (549755813888 : Int) = (206682549353 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) = N3.frac (206682549353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P03AtanValue.lo = N3.frac (839185154639) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082P03AtanValue.hi = N3.frac (419592577321) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((826730197411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1372293058141 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1372293058141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1805498159106398752359 : Int) * (-1372293058141 : Int) * (3943751456655067260620279644160000 : Int) = (-2477672590228065731676119047904619 : Int) * 1793410527468525861250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2477672590228065731676119047904619) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (839185154639 : Int) * (12324223302047085189438373888 : Int) = (9899022754443614619669765625 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.lo) = N3.frac (9899022754443614619669765625) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2477672590228065731676119047904619 : Int) * 12324223302047085189438373888 + (9899022754443614619669765625 : Int) * 3943751456655067260620279644160000) * (3943751456655067260620279644160000 : Int) = (690014691193890946618205952095381 : Int) * 3943751456655067260620279644160000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.lo)) = N3.frac (690014691193890946618205952095381) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((206682549353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-343073264535 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) - (1 : Rat)) = N3.frac (-343073264535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1793410527468525861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (197187572832753363031013982208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1805498159106398752359 : Int) * (-343073264535 : Int) * (197187572832753363031013982208000 : Int) = (-123883629511313011675850632457613 : Int) * 1793410527468525861250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) - (1 : Rat))) = N3.frac (-123883629511313011675850632457613) (197187572832753363031013982208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (419592577321 : Int) * (6162111651023542594719186944 : Int) = (4949511377239501300308359375 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.hi) = N3.frac (4949511377239501300308359375) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (197187572832753363031013982208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (197187572832753363031013982208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-123883629511313011675850632457613 : Int) * 6162111651023542594719186944 + (4949511377239501300308359375 : Int) * 197187572832753363031013982208000) * (197187572832753363031013982208000 : Int) = (34500734560351029934016867542387 : Int) * 197187572832753363031013982208000 * 6162111651023542594719186944 := rfl
  have hBridge77 : ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.hi)) = N3.frac (34500734560351029934016867542387) (197187572832753363031013982208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3943751456655067260620279644160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (192374997421 : Int) * 3943751456655067260620279644160000 ≤ (690014691193890946618205952095381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865449994805317379625443609542656 rfl
  have hInt80 : (690014691193890946618205952095381 : Int) * 1099511627776 < ((192374997421 : Int)+1) * 3943751456655067260620279644160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078301461849749880994836034617343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.lo))) = N3.frac (192374997421) 1099511627776 := root129_rdn_cert (192374997421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (197187572832753363031013982208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((192374997425 : Int)-1) * 197187572832753363031013982208000 < (34500734560351029934016867542387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173520036790336246398529214349311 rfl
  have hInt84 : (34500734560351029934016867542387 : Int) * 1099511627776 ≤ (192374997425 : Int) * 197187572832753363031013982208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23667536042417116632484767858688 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.hi))) = N3.frac (192374997425) 1099511627776 := root129_rup_cert (192374997425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P03.g.lo = N3.frac (192374997421) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (192374997421 : Int) * 1099511627776 = (192374997421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.lo))) = q11EdgeS004G039082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P03.g.hi = N3.frac (192374997425) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (192374997425 : Int) * 1099511627776 = (192374997425 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P03AtanValue.hi))) = q11EdgeS004G039082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P03.l.lo = N3.frac (826730197411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826730197411 : Int) * 2199023255552 = (826730197411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.lo) = q11EdgeS004G039082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P03.l.hi = N3.frac (206682549353) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (206682549353 : Int) * 549755813888 = (206682549353 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P03LogValue.hi) = q11EdgeS004G039082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P03.a.lo = N3.frac (839185154639) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839185154639 : Int) * 1099511627776 = (839185154639 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082P03AtanValue.lo = q11EdgeS004G039082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P03.a.hi = N3.frac (419592577321) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419592577321 : Int) * 549755813888 = (419592577321 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G039082P03AtanValue.hi = q11EdgeS004G039082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P03_exact : edge (q11EdgeS004G039082X - pinnedEdge 3) q11EdgeS004G039082Y = q11EdgeS004G039082P03 := by
  rw [q11EdgeS004G039082P03U_exact]
  exact q11EdgeS004G039082P03AtU_exact

end Li2Lean.P0.Q11Data
end
