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
def q11EdgeS004G039082P04U : Rat := ((6325287372691332078811 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082P04LogArgument : Rat := ((97003243289082343900023894192577138715173721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082P04AtanArgument : Rat := ((6325287372691332078811 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082P04U_exact : q11EdgeS004G039082X - pinnedEdge 4 = q11EdgeS004G039082P04U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (24 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (6325287372691332078811 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 4) = N3.frac (6325287372691332078811) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P04U = N3.frac (6325287372691332078811) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6325287372691332078811 : Int) * 7173642109874103445000 = (6325287372691332078811 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 4) = q11EdgeS004G039082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P04LogArgument_exact : q11EdgeS004G039082P04U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P04LogArgument := by
  have hBridge1 : q11EdgeS004G039082P04U = N3.frac (6325287372691332078811) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6325287372691332078811 : Int) * (6325287372691332078811 : Int) * (51461141120558978443111987842560868025000000 : Int) = (40009260347128414520401394192577138715173721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082P04U * q11EdgeS004G039082P04U) = N3.frac (40009260347128414520401394192577138715173721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04U ^ 2) = (q11EdgeS004G039082P04U * q11EdgeS004G039082P04U) := pow_two q11EdgeS004G039082P04U
  have hBridge8 : (q11EdgeS004G039082P04U ^ 2) = N3.frac (40009260347128414520401394192577138715173721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40009260347128414520401394192577138715173721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P04U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P04LogArgument = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 = (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P04U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P04AtanArgument_exact : q11EdgeS004G039082P04U / q11EdgeS004G039082Y = q11EdgeS004G039082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P04U = N3.frac (6325287372691332078811) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6325287372691332078811 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (6325287372691332078811 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P04U / q11EdgeS004G039082Y) = N3.frac (6325287372691332078811) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P04AtanArgument = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6325287372691332078811 : Int) * 7549435935350000000000 = (6325287372691332078811 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P04U / q11EdgeS004G039082Y) = q11EdgeS004G039082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P04LogK : Int := 1
def q11EdgeS004G039082P04LogDown : Rat := ((1036278943741 : Rat) / 1099511627776)
def q11EdgeS004G039082P04LogUp : Rat := ((518139471871 : Rat) / 549755813888)
def q11EdgeS004G039082P04LogY : Rat := ((-63232684035 : Rat) / 2135790571517)
theorem q11EdgeS004G039082P04LogK_exact : logRed q11EdgeS004G039082P04LogArgument = q11EdgeS004G039082P04LogK := by
  have hBridge1 : q11EdgeS004G039082P04LogArgument = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20328297407962036245275217455338581515976681 : Int) * 97003243289082343900023894192577138715173721 + (-38318442540901514612812688378779123667553356 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P04LogArgument.num = (97003243289082343900023894192577138715173721 : Int) ∧ q11EdgeS004G039082P04LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (20328297407962036245275217455338581515976681) (-38318442540901514612812688378779123667553356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 97003243289082343900023894192577138715173721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (97003243289082343900023894192577138715173721 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 97003243289082343900023894192577138715173721 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97003243289082343900023894192577138715173721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P04LogArgument / pow2z (1 : Int)) = N3.frac (97003243289082343900023894192577138715173721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102922282241117956886223975685121736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102922282241117956886223975685121736049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (97003243289082343900023894192577138715173721 : Int) * 3 ≤ (4 : Int) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120679399097224795844824220162755528054478837 rfl
  have hBridge42 : (q11EdgeS004G039082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102922282241117956886223975685121736050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102922282241117956886223975685121736049999999 rfl
  have hInt45 : (2 : Int) * 102922282241117956886223975685121736050000000 ≤ (97003243289082343900023894192577138715173721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85165165385011117927623731207487944045521163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 97003243289082343900023894192577138715173721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G039082P04LogDown_exact : rdn (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK) = q11EdgeS004G039082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogArgument = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97003243289082343900023894192577138715173721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK) = N3.frac (97003243289082343900023894192577138715173721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036278943741 : Int) * 102922282241117956886223975685121736050000000 ≤ (97003243289082343900023894192577138715173721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91477429772537272047263562271005644278874496 rfl
  have hInt18 : (97003243289082343900023894192577138715173721 : Int) * 1099511627776 < ((1036278943741 : Int)+1) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11444852468580684838960413414116091771125503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK)) = N3.frac (1036278943741) 1099511627776 := root129_rdn_cert (1036278943741 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P04LogDown = N3.frac (1036278943741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036278943741 : Int) * 1099511627776 = (1036278943741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK)) = q11EdgeS004G039082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P04LogUp_exact : rup (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK) = q11EdgeS004G039082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogArgument = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102922282241117956886223975685121736050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97003243289082343900023894192577138715173721 : Int) * 1 * (102922282241117956886223975685121736050000000 : Int) = (97003243289082343900023894192577138715173721 : Int) * 51461141120558978443111987842560868025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK) = N3.frac (97003243289082343900023894192577138715173721) (102922282241117956886223975685121736050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102922282241117956886223975685121736050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036278943742 : Int)-1) * 102922282241117956886223975685121736050000000 < (97003243289082343900023894192577138715173721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91477429772537272047263562271005644278874495 rfl
  have hInt18 : (97003243289082343900023894192577138715173721 : Int) * 1099511627776 ≤ (1036278943742 : Int) * 102922282241117956886223975685121736050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11444852468580684838960413414116091771125504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK)) = N3.frac (1036278943742) 1099511627776 := root129_rup_cert (1036278943742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P04LogUp = N3.frac (518139471871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036278943742 : Int) * 549755813888 = (518139471871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P04LogArgument / pow2z q11EdgeS004G039082P04LogK)) = q11EdgeS004G039082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P04LogY_exact : logCoordinate q11EdgeS004G039082P04LogDown = q11EdgeS004G039082P04LogY := by
  have hBridge1 : q11EdgeS004G039082P04LogDown = N3.frac (1036278943741) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1036278943741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-63232684035 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P04LogDown - (1 : Rat)) = N3.frac (-63232684035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1036278943741 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2135790571517 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P04LogDown + (1 : Rat)) = N3.frac (2135790571517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63232684035 : Int) * 1099511627776 * (2135790571517 : Int) = (-63232684035 : Int) * 1099511627776 * (2135790571517 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P04LogDown - (1 : Rat)) / (q11EdgeS004G039082P04LogDown + (1 : Rat))) = N3.frac (-63232684035) (2135790571517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P04LogDown = ((q11EdgeS004G039082P04LogDown - (1 : Rat)) / (q11EdgeS004G039082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P04LogDown = N3.frac (-63232684035) (2135790571517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt23 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63232684035 : Int) * 2135790571517 = (-63232684035 : Int) * 2135790571517 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P04LogDown = q11EdgeS004G039082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P04LogH0 : Rat := ((152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348 : Rat) / 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573)
def q11EdgeS004G039082P04LogH1 : Rat := ((33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637 : Rat) / 100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871)
def q11EdgeS004G039082P04LogH2 : Rat := ((7313322471060113103603549277898296402682603451041252815966797921351281038688 : Rat) / 36543717032228791551724155427033934717977628555789190435114971762972853119065)
def q11EdgeS004G039082P04LogH3 : Rat := ((229046433704457723466181458468828939248548516579431 : Rat) / 1602231940281666095890616065080512709663704358017117)
def q11EdgeS004G039082P04LogH4 : Rat := ((50213600370162479703425204 : Rat) / 451598535172710435676447611)
def q11EdgeS004G039082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P04LogP1 : Rat := ((3998372330270143881225 : Rat) / 4561601365380913491681289)
def q11EdgeS004G039082P04LogP2 : Rat := ((15986981291469900539690670725063306907500625 : Rat) / 20808207016645014232345663182863801424203952701521)
def q11EdgeS004G039082P04LogP3 : Rat := ((63921903640359700520900386503290923787840455069531820901613265625 : Rat) / 94918745538256601433049754355932297968773061183868027104194731851877540569)
def q11EdgeS004G039082P04LogP4 : Rat := ((255583570813808608954551918134858568255041682391987157741079686977943542689884375390625 : Rat) / 432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441)
def q11EdgeS004G039082P04LogP5 : Rat := ((1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625 : Rat) / 1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449)
def q11EdgeS004G039082P04LogP6 : Rat := ((4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625 : Rat) / 9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761)
theorem q11EdgeS004G039082P04LogH6_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 6 0 = q11EdgeS004G039082P04LogH6 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P04LogH5_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 5 1 = q11EdgeS004G039082P04LogH5 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4561601365380913491681289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH6)) = q11EdgeS004G039082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 5 0 q11EdgeS004G039082P04LogH6 q11EdgeS004G039082P04LogH5 q11EdgeS004G039082P04LogH6_exact hBridge32
theorem q11EdgeS004G039082P04LogH4_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 4 2 = q11EdgeS004G039082P04LogH4 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH4 = N3.frac (50213600370162479703425204) (451598535172710435676447611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50177615019190048408494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (1 : Int) * (50177615019190048408494179 : Int) = (3998372330270143881225 : Int) * 4561601365380913491681289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH5) = N3.frac (3998372330270143881225) (50177615019190048408494179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50177615019190048408494179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (451598535172710435676447611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50177615019190048408494179 + (3998372330270143881225 : Int) * 9) * (451598535172710435676447611 : Int) = (50213600370162479703425204 : Int) * 9 * 50177615019190048408494179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH5)) = N3.frac (50213600370162479703425204) (451598535172710435676447611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (451598535172710435676447611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451598535172710435676447611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50213600370162479703425204 : Int) * 451598535172710435676447611 = (50213600370162479703425204 : Int) * 451598535172710435676447611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH5)) = q11EdgeS004G039082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 4 1 q11EdgeS004G039082P04LogH5 q11EdgeS004G039082P04LogH4 q11EdgeS004G039082P04LogH5_exact hBridge32
theorem q11EdgeS004G039082P04LogH3_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 3 3 = q11EdgeS004G039082P04LogH3 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH3 = N3.frac (229046433704457723466181458468828939248548516579431) (1602231940281666095890616065080512709663704358017117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH4 = N3.frac (50213600370162479703425204) (451598535172710435676447611) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451598535172710435676447611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228890277183095156555802295011501815666243479716731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (50213600370162479703425204 : Int) * (228890277183095156555802295011501815666243479716731 : Int) = (22308074480366701482737636761017654615005266100 : Int) * 4561601365380913491681289 * 451598535172710435676447611 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH4) = N3.frac (22308074480366701482737636761017654615005266100) (228890277183095156555802295011501815666243479716731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228890277183095156555802295011501815666243479716731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1602231940281666095890616065080512709663704358017117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228890277183095156555802295011501815666243479716731 + (22308074480366701482737636761017654615005266100 : Int) * 7) * (1602231940281666095890616065080512709663704358017117 : Int) = (229046433704457723466181458468828939248548516579431 : Int) * 7 * 228890277183095156555802295011501815666243479716731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH4)) = N3.frac (229046433704457723466181458468828939248548516579431) (1602231940281666095890616065080512709663704358017117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1602231940281666095890616065080512709663704358017117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1602231940281666095890616065080512709663704358017117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229046433704457723466181458468828939248548516579431 : Int) * 1602231940281666095890616065080512709663704358017117 = (229046433704457723466181458468828939248548516579431 : Int) * 1602231940281666095890616065080512709663704358017117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH4)) = q11EdgeS004G039082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 3 2 q11EdgeS004G039082P04LogH4 q11EdgeS004G039082P04LogH3 q11EdgeS004G039082P04LogH4_exact hBridge32
theorem q11EdgeS004G039082P04LogH2_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 2 4 = q11EdgeS004G039082P04LogH2 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH2 = N3.frac (7313322471060113103603549277898296402682603451041252815966797921351281038688) (36543717032228791551724155427033934717977628555789190435114971762972853119065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH3 = N3.frac (229046433704457723466181458468828939248548516579431) (1602231940281666095890616065080512709663704358017117) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1602231940281666095890616065080512709663704358017117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7308743406445758310344831085406786943595525711157838087022994352594570623813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (229046433704457723466181458468828939248548516579431 : Int) * (7308743406445758310344831085406786943595525711157838087022994352594570623813 : Int) = (915812922870958651743638498301891817415547976682945788760713751342082975 : Int) * 4561601365380913491681289 * 1602231940281666095890616065080512709663704358017117 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH3) = N3.frac (915812922870958651743638498301891817415547976682945788760713751342082975) (7308743406445758310344831085406786943595525711157838087022994352594570623813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7308743406445758310344831085406786943595525711157838087022994352594570623813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36543717032228791551724155427033934717977628555789190435114971762972853119065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7308743406445758310344831085406786943595525711157838087022994352594570623813 + (915812922870958651743638498301891817415547976682945788760713751342082975 : Int) * 5) * (36543717032228791551724155427033934717977628555789190435114971762972853119065 : Int) = (7313322471060113103603549277898296402682603451041252815966797921351281038688 : Int) * 5 * 7308743406445758310344831085406786943595525711157838087022994352594570623813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH3)) = N3.frac (7313322471060113103603549277898296402682603451041252815966797921351281038688) (36543717032228791551724155427033934717977628555789190435114971762972853119065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36543717032228791551724155427033934717977628555789190435114971762972853119065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36543717032228791551724155427033934717977628555789190435114971762972853119065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7313322471060113103603549277898296402682603451041252815966797921351281038688 : Int) * 36543717032228791551724155427033934717977628555789190435114971762972853119065 = (7313322471060113103603549277898296402682603451041252815966797921351281038688 : Int) * 36543717032228791551724155427033934717977628555789190435114971762972853119065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH3)) = q11EdgeS004G039082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 2 3 q11EdgeS004G039082P04LogH3 q11EdgeS004G039082P04LogH2 q11EdgeS004G039082P04LogH3_exact hBridge32
theorem q11EdgeS004G039082P04LogH1_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 1 5 = q11EdgeS004G039082P04LogH1 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH1 = N3.frac (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637) (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH2 = N3.frac (7313322471060113103603549277898296402682603451041252815966797921351281038688) (36543717032228791551724155427033934717977628555789190435114971762972853119065) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36543717032228791551724155427033934717977628555789190435114971762972853119065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (7313322471060113103603549277898296402682603451041252815966797921351281038688 : Int) * (33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957 : Int) = (5848277242125926263420208283326994445248330262408397789189618062144841951270571211891385140366560 : Int) * 4561601365380913491681289 * 36543717032228791551724155427033934717977628555789190435114971762972853119065 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH2) = N3.frac (5848277242125926263420208283326994445248330262408397789189618062144841951270571211891385140366560) (33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957 + (5848277242125926263420208283326994445248330262408397789189618062144841951270571211891385140366560 : Int) * 3) * (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 : Int) = (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637 : Int) * 3 * 33339573902061719877680927286655766158213666087034086208845721699152387577764173908192459986909934957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH2)) = N3.frac (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637) (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637 : Int) * 100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 = (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637 : Int) * 100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH2)) = q11EdgeS004G039082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 1 4 q11EdgeS004G039082P04LogH2 q11EdgeS004G039082P04LogH1 q11EdgeS004G039082P04LogH2_exact hBridge32
theorem q11EdgeS004G039082P04LogH0_exact : hsum (q11EdgeS004G039082P04LogY ^ 2) 0 6 = q11EdgeS004G039082P04LogH0 := by
  have hBridge1 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt2 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge6 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge8 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P04LogH0 = N3.frac (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348) (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P04LogH1 = N3.frac (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637) (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871) := rfl
  have hInt19 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3998372330270143881225 : Int) * (33357118733788097656471187911505747141549411077821311402213290553338822103617985621828134142331034637 : Int) * (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) = (44458060187571395758066972478407840482182740982689271854532927095311193593085374628732212440273862609987212158536362996775 : Int) * 4561601365380913491681289 * 100018721706185159633042781859967298474640998261102258626537165097457162733292521724577379960729804871 := rfl
  have hBridge23 : ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH1) = N3.frac (44458060187571395758066972478407840482182740982689271854532927095311193593085374628732212440273862609987212158536362996775) (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 + (44458060187571395758066972478407840482182740982689271854532927095311193593085374628732212440273862609987212158536362996775 : Int) * 1) * (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) = (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348 : Int) * 1 * 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH1)) = N3.frac (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348) (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348 : Int) * 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 = (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348 : Int) * 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P04LogY ^ 2) * q11EdgeS004G039082P04LogH1)) = q11EdgeS004G039082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 0 5 q11EdgeS004G039082P04LogH1 q11EdgeS004G039082P04LogH0 q11EdgeS004G039082P04LogH1_exact hBridge32
theorem q11EdgeS004G039082P04LogP0_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P04LogP0 := by
  have hBridge1 : q11EdgeS004G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P04LogP1_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P04LogP1 := by
  have hBridge1 : q11EdgeS004G039082P04LogP1 = N3.frac (3998372330270143881225) (4561601365380913491681289) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3998372330270143881225 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 1 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP0 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3998372330270143881225 : Int) * 4561601365380913491681289 = (3998372330270143881225 : Int) * 4561601365380913491681289 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP0 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 0 q11EdgeS004G039082P04LogP0 q11EdgeS004G039082P04LogP1 q11EdgeS004G039082P04LogP0_exact hBridge19
theorem q11EdgeS004G039082P04LogP2_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P04LogP2 := by
  have hBridge1 : q11EdgeS004G039082P04LogP2 = N3.frac (15986981291469900539690670725063306907500625) (20808207016645014232345663182863801424203952701521) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP1 = N3.frac (3998372330270143881225) (4561601365380913491681289) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20808207016645014232345663182863801424203952701521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3998372330270143881225 : Int) * (3998372330270143881225 : Int) * (20808207016645014232345663182863801424203952701521 : Int) = (15986981291469900539690670725063306907500625 : Int) * 4561601365380913491681289 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP1 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (15986981291469900539690670725063306907500625) (20808207016645014232345663182863801424203952701521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20808207016645014232345663182863801424203952701521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20808207016645014232345663182863801424203952701521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15986981291469900539690670725063306907500625 : Int) * 20808207016645014232345663182863801424203952701521 = (15986981291469900539690670725063306907500625 : Int) * 20808207016645014232345663182863801424203952701521 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP1 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 1 q11EdgeS004G039082P04LogP1 q11EdgeS004G039082P04LogP2 q11EdgeS004G039082P04LogP1_exact hBridge19
theorem q11EdgeS004G039082P04LogP3_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P04LogP3 := by
  have hBridge1 : q11EdgeS004G039082P04LogP3 = N3.frac (63921903640359700520900386503290923787840455069531820901613265625) (94918745538256601433049754355932297968773061183868027104194731851877540569) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP2 = N3.frac (15986981291469900539690670725063306907500625) (20808207016645014232345663182863801424203952701521) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (20808207016645014232345663182863801424203952701521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94918745538256601433049754355932297968773061183868027104194731851877540569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15986981291469900539690670725063306907500625 : Int) * (3998372330270143881225 : Int) * (94918745538256601433049754355932297968773061183868027104194731851877540569 : Int) = (63921903640359700520900386503290923787840455069531820901613265625 : Int) * 20808207016645014232345663182863801424203952701521 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP2 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (63921903640359700520900386503290923787840455069531820901613265625) (94918745538256601433049754355932297968773061183868027104194731851877540569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94918745538256601433049754355932297968773061183868027104194731851877540569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94918745538256601433049754355932297968773061183868027104194731851877540569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63921903640359700520900386503290923787840455069531820901613265625 : Int) * 94918745538256601433049754355932297968773061183868027104194731851877540569 = (63921903640359700520900386503290923787840455069531820901613265625 : Int) * 94918745538256601433049754355932297968773061183868027104194731851877540569 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP2 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 2 q11EdgeS004G039082P04LogP2 q11EdgeS004G039082P04LogP3 q11EdgeS004G039082P04LogP2_exact hBridge19
theorem q11EdgeS004G039082P04LogP4_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P04LogP4 := by
  have hBridge1 : q11EdgeS004G039082P04LogP4 = N3.frac (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625) (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP3 = N3.frac (63921903640359700520900386503290923787840455069531820901613265625) (94918745538256601433049754355932297968773061183868027104194731851877540569) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (94918745538256601433049754355932297968773061183868027104194731851877540569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63921903640359700520900386503290923787840455069531820901613265625 : Int) * (3998372330270143881225 : Int) * (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 : Int) = (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625 : Int) * 94918745538256601433049754355932297968773061183868027104194731851877540569 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP3 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625) (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625 : Int) * 432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 = (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625 : Int) * 432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP3 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 3 q11EdgeS004G039082P04LogP3 q11EdgeS004G039082P04LogP4 q11EdgeS004G039082P04LogP3_exact hBridge19
theorem q11EdgeS004G039082P04LogP5_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P04LogP5 := by
  have hBridge1 : q11EdgeS004G039082P04LogP5 = N3.frac (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625) (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP4 = N3.frac (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625) (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255583570813808608954551918134858568255041682391987157741079686977943542689884375390625 : Int) * (3998372330270143881225 : Int) * (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 : Int) = (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625 : Int) * 432981479247554803606245808917607352704073585545897223491502879209771267243690570236265714115713441 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP4 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625) (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625 : Int) * 1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 = (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625 : Int) * 1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP4 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 4 q11EdgeS004G039082P04LogP4 q11EdgeS004G039082P04LogP5 q11EdgeS004G039082P04LogP4_exact hBridge19
theorem q11EdgeS004G039082P04LogP6_exact : (q11EdgeS004G039082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P04LogP6 := by
  have hBridge1 : q11EdgeS004G039082P04LogP6 = N3.frac (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625) (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761) := rfl
  have hBridge2 : q11EdgeS004G039082P04LogP5 = N3.frac (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625) (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449) := rfl
  have hBridge3 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hInt4 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge8 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge10 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge9.trans hBridge8
  have hInt11 : (1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1021918277613572261756657506466144652570094202467633200982803477370202351655637217052379783120758312978515625 : Int) * (3998372330270143881225 : Int) * (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 : Int) = (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625 : Int) * 1975088906920293652136073476954648717701958857884053799936130040855057078048246492618612033734601573287566581871112825505449 * 4561601365380913491681289 := rfl
  have hBridge15 : (q11EdgeS004G039082P04LogP5 * (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625) (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625 : Int) * 9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 = (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625 : Int) * 9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 := rfl
  have hBridge19 : (q11EdgeS004G039082P04LogP5 * (q11EdgeS004G039082P04LogY ^ 2)) = q11EdgeS004G039082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04LogY ^ 2) 5 q11EdgeS004G039082P04LogP5 q11EdgeS004G039082P04LogP6 q11EdgeS004G039082P04LogP5_exact hBridge19
def q11EdgeS004G039082P04LogPositive : QI := ⟨((696999587975 : Rat) / 1099511627776), ((696999587977 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P04LogPositive_exact : logPos q11EdgeS004G039082P04LogArgument q11EdgeS004G039082P04LogK = q11EdgeS004G039082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P04LogArgument q11EdgeS004G039082P04LogK q11EdgeS004G039082P04LogDown q11EdgeS004G039082P04LogUp q11EdgeS004G039082P04LogY q11EdgeS004G039082P04LogH0 q11EdgeS004G039082P04LogP6 q11EdgeS004G039082P04LogPositive
    q11EdgeS004G039082P04LogDown_exact q11EdgeS004G039082P04LogUp_exact q11EdgeS004G039082P04LogY_exact q11EdgeS004G039082P04LogH0_exact q11EdgeS004G039082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04LogDown = N3.frac (1036278943741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P04LogUp = N3.frac (518139471871) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082P04LogY = N3.frac (-63232684035) (2135790571517) := rfl
  have hBridge7 : q11EdgeS004G039082P04LogH0 = N3.frac (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348) (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573) := rfl
  have hBridge8 : q11EdgeS004G039082P04LogP6 = N3.frac (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625) (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1036278943741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036278943740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2135790571517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135790571516 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63232684035 : Int) * 1 < (0 : Int) * 2135790571517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63232684034 rfl
  have hBridge16 : q11EdgeS004G039082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P04LogY) = N3.frac (63232684035) (2135790571517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63232684035) (2135790571517))
  have hInt18 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63232684035 : Int) * (152126303893050182610235724697986359103533014798054831866936546072934706203308065306261858810004595005752614016234223926916348 : Int) * (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) = (-9619354507481632629392087136697017245933748976916380516047047781224100342539333365278001625104801652896894049463851042124138364960104180 : Int) * 2135790571517 * 152081845832862611214477657725507951263050832057072142595082013145839395009714979931633126597564321143142626804075687563919573 := rfl
  have hBridge22 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0) = N3.frac (-9619354507481632629392087136697017245933748976916380516047047781224100342539333365278001625104801652896894049463851042124138364960104180) (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9619354507481632629392087136697017245933748976916380516047047781224100342539333365278001625104801652896894049463851042124138364960104180 : Int) * (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) = (-19238709014963265258784174273394034491867497953832761032094095562448200685078666730556003250209603305793788098927702084248276729920208360 : Int) * 1 * 324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) = N3.frac (-19238709014963265258784174273394034491867497953832761032094095562448200685078666730556003250209603305793788098927702084248276729920208360) (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19242550931520236095598800947083465422786323653087192565617407713773037414728441361419926631037077405334556391958845682082822354183226126389861409892048493755437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63232684035 : Int) * (4086009765007430733672634008668973955893522895147566730617447635097963265219042456620315627946528715965742153005855750976806640625 : Int) * (19242550931520236095598800947083465422786323653087192565617407713773037414728441361419926631037077405334556391958845682082822354183226126389861409892048493755437 : Int) = (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 2135790571517 * 9009568254556307481700737398303732930874191844077223141851525361676390134574551252593241097067457630493809684017724823753638820752428003888240843761 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) = N3.frac (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875) (19242550931520236095598800947083465422786323653087192565617407713773037414728441361419926631037077405334556391958845682082822354183226126389861409892048493755437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2135790571517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63232684035 : Int) * (-63232684035 : Int) * (4561601365380913491681289 : Int) = (3998372330270143881225 : Int) * 2135790571517 * 2135790571517 := rfl
  have hBridge37 : (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) = N3.frac (3998372330270143881225) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P04LogY ^ 2) = (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogY) := pow_two q11EdgeS004G039082P04LogY
  have hBridge39 : (q11EdgeS004G039082P04LogY ^ 2) = N3.frac (3998372330270143881225) (4561601365380913491681289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4561601365380913491681289 - (3998372330270143881225 : Int) * 1) * (4561601365380913491681289 : Int) = (4557602993050643347800064 : Int) * 1 * 4561601365380913491681289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2)) = N3.frac (4557602993050643347800064) (4561601365380913491681289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19242550931520236095598800947083465422786323653087192565617407713773037414728441361419926631037077405334556391958845682082822354183226126389861409892048493755437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4561601365380913491681289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19225684292582359558046014162384904165835216305642076541841575583849061329644600054413055792311724980970674045064319486292365485456078358752589931503536949952512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4557602993050643347800064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 4561601365380913491681289 * (19225684292582359558046014162384904165835216305642076541841575583849061329644600054413055792311724980970674045064319486292365485456078358752589931503536949952512 : Int) = (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 19242550931520236095598800947083465422786323653087192565617407713773037414728441361419926631037077405334556391958845682082822354183226126389861409892048493755437 * (4557602993050643347800064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))) = N3.frac (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875) (19225684292582359558046014162384904165835216305642076541841575583849061329644600054413055792311724980970674045064319486292365485456078358752589931503536949952512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19225684292582359558046014162384904165835216305642076541841575583849061329644600054413055792311724980970674045064319486292365485456078358752589931503536949952512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * (9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 : Int) = (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 1 * 19225684292582359558046014162384904165835216305642076541841575583849061329644600054413055792311724980970674045064319486292365485456078358752589931503536949952512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2)))) = N3.frac (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875) (9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G039082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G039082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((518139471871 : Int) * 1099511627776 - (1036278943741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036278943741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1036278943741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1036278943741 : Int) = (1 : Int) * 1099511627776 * (1036278943741 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) / q11EdgeS004G039082P04LogDown) = N3.frac (1) (1036278943741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19238709014963265258784174273394034491867497953832761032094095562448200685078666730556003250209603305793788098927702084248276729920208360 : Int) * 9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 - (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241) * (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) = (-43841198894513486100072782828244975689889388105609725786633274955003453871958617461422775952322060237042398042823507440305810278049240482703916956801973584651895 : Int) * 324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 * 9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) = N3.frac (-43841198894513486100072782828244975689889388105609725786633274955003453871958617461422775952322060237042398042823507440305810278049240482703916956801973584651895) (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43841198894513486100072782828244975689889388105609725786633274955003453871958617461422775952322060237042398042823507440305810278049240482703916956801973584651895 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) * (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Int) = (223740869656773303764649610907415151273859222004252165359458018857926528301716204973443033624877066221534157008757397775410712574640499451834354749734734926343581160167528795677 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogK : Rat) * L2.lo)) = N3.frac (223740869656773303764649610907415151273859222004252165359458018857926528301716204973443033624877066221534157008757397775410712574640499451834354749734734926343581160167528795677) (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19238709014963265258784174273394034491867497953832761032094095562448200685078666730556003250209603305793788098927702084248276729920208360 : Int) * 9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 + (258369364434639467009469901396360681060659159331904521776211026768307487421632616724722612063915466171716033445299902206304056919930419921875 : Int) * 324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241) * (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) = (-43841198894513486060283900705310497770431023290570180903291764417890157518422119339103422889390637261435115784980525649861541127473055542933092191132688916683145 : Int) * 324814972428729921265910210058190137537239118604196496194849932370239228538492674755458901042981515114480717667321455927068514286292602241 * 9612842146291179779023007081192452082917608152821038270920787791924530664822300027206527896155862490485337022532159743146182742728039179376294965751768474976256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) = N3.frac (-43841198894513486060283900705310497770431023290570180903291764417890157518422119339103422889390637261435115784980525649861541127473055542933092191132688916683145) (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036278943741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43841198894513486060283900705310497770431023290570180903291764417890157518422119339103422889390637261435115784980525649861541127473055542933092191132688916683145 : Int) * 1036278943741 + (1 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) * (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) = (-43841198893799210382161641913551783263232345838962022697064877188698647040005228842965645780802983743379842365332922768118818536176612852367493211184231285791113 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 * 1036278943741 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) / q11EdgeS004G039082P04LogDown)) = N3.frac (-43841198893799210382161641913551783263232345838962022697064877188698647040005228842965645780802983743379842365332922768118818536176612852367493211184231285791113) (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43841198893799210382161641913551783263232345838962022697064877188698647040005228842965645780802983743379842365332922768118818536176612852367493211184231285791113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712) * (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Int) = (223740869657113896968504805838425213143309702375679473394332483653073483209521785722208654348940173519315842993127908870435948080987966841207504534208059375726723971162099610083 : Int) * 740188845264420842984771545251818810384655827767219946860900659978188861191317102094902648004001411767370950734976300222256071190059016811974712362886172573171712 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) / q11EdgeS004G039082P04LogDown)) + ((q11EdgeS004G039082P04LogK : Rat) * L2.hi)) = N3.frac (223740869657113896968504805838425213143309702375679473394332483653073483209521785722208654348940173519315842993127908870435948080987966841207504534208059375726723971162099610083) (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (696999587975 : Int) * 352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 ≤ (223740869656773303764649610907415151273859222004252165359458018857926528301716204973443033624877066221534157008757397775410712574640499451834354749734734926343581160167528795677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224430635946045520294212159211072002953418748714016051557982163863807912225760917838272276090420616690842759776319546410230306917014059909486334272782423664966158994171181924352 rfl
  have hInt115 : (223740869656773303764649610907415151273859222004252165359458018857926528301716204973443033624877066221534157008757397775410712574640499451834354749734734926343581160167528795677 : Int) * 1099511627776 < ((696999587975 : Int)+1) * 352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128518909563493532184946025437355393050617118866025808479297279866636452890032835830943235233508889500110948269151788153147107400145123979890645728136046991033841005828818075647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogK : Rat) * L2.lo))) = N3.frac (696999587975) 1099511627776 := root129_rdn_cert (696999587975 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((696999587977 : Int)-1) * 352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 < (223740869657113896968504805838425213143309702375679473394332483653073483209521785722208654348940173519315842993127908870435948080987966841207504534208059375726723971162099610083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245967278416774845003711120476611886762559419016560754249537495944349644322263709190723602298977421056794600515113119228708342144603999814637890463302224220279024640214232465407 rfl
  have hInt119 : (223740869657113896968504805838425213143309702375679473394332483653073483209521785722208654348940173519315842993127908870435948080987966841207504534208059375726723971162099610083 : Int) * 1099511627776 ≤ (696999587977 : Int) * 352949545509539052479158184648427396004035867580041860037279443730444365115793753669215511323929506190953708045471334563377414317159183889376980000918470656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106982267092764207475447064171815509241476448563481105787741947786094720793530044478491909024952085134159107530358215334669072172555184074739089537616246435720975359785767534592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) / q11EdgeS004G039082P04LogDown)) + ((q11EdgeS004G039082P04LogK : Rat) * L2.hi))) = N3.frac (696999587977) 1099511627776 := root129_rup_cert (696999587977 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P04LogPositive.lo = N3.frac (696999587975) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082P04LogPositive.hi = N3.frac (696999587977) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (696999587975 : Int) * 1099511627776 = (696999587975 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogK : Rat) * L2.lo))) = q11EdgeS004G039082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (696999587977 : Int) * 1099511627776 = (696999587977 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P04LogY * q11EdgeS004G039082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P04LogY) * q11EdgeS004G039082P04LogP6) / ((1 : Rat) - (q11EdgeS004G039082P04LogY ^ 2))))) + ((q11EdgeS004G039082P04LogUp - q11EdgeS004G039082P04LogDown) / q11EdgeS004G039082P04LogDown)) + ((q11EdgeS004G039082P04LogK : Rat) * L2.hi))) = q11EdgeS004G039082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P04LogValue : QI := ⟨((696999587975 : Rat) / 1099511627776), ((696999587977 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P04LogValue_exact : logI q11EdgeS004G039082P04LogArgument = q11EdgeS004G039082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P04LogArgument q11EdgeS004G039082P04LogK q11EdgeS004G039082P04LogPositive q11EdgeS004G039082P04LogValue q11EdgeS004G039082P04LogK_exact q11EdgeS004G039082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04LogArgument = N3.frac (97003243289082343900023894192577138715173721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (97003243289082343900023894192577138715173721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97003243289082343900023894192577138715173720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P04LogPositive.lo = N3.frac (696999587975) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082P04LogPositive.hi = N3.frac (696999587977) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082P04LogValue.lo = N3.frac (696999587975) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082P04LogValue.hi = N3.frac (696999587977) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (696999587975 : Int) * 1099511627776 = (696999587975 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082P04LogPositive.lo = q11EdgeS004G039082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (696999587977 : Int) * 1099511627776 = (696999587977 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082P04LogPositive.hi = q11EdgeS004G039082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P04AtanMagnitude : Rat := ((6325287372691332078811 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P04AtanReduced : Rat := ((6325287372691332078811 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P04AtanRatio : Rat := ((2652841684715328315244 : Rat) / 49173605859473996236433)
def q11EdgeS004G039082P04AtanDown : Rat := ((14829247459 : Rat) / 274877906944)
def q11EdgeS004G039082P04AtanUp : Rat := ((59316989837 : Rat) / 1099511627776)
def q11EdgeS004G039082P04AtanIndex : Nat := 3
theorem q11EdgeS004G039082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P04AtanArgument = q11EdgeS004G039082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P04AtanArgument = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (6325287372691332078811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6325287372691332078811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P04AtanMagnitude = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6325287372691332078811 : Int) * 7549435935350000000000 = (6325287372691332078811 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P04AtanArgument = q11EdgeS004G039082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P04AtanMagnitude = q11EdgeS004G039082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P04AtanMagnitude = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (6325287372691332078811 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224148562658667921189 rfl
  have hBridge6 : q11EdgeS004G039082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P04AtanReduced = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6325287372691332078811 : Int) * 7549435935350000000000 = (6325287372691332078811 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P04AtanMagnitude = q11EdgeS004G039082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P04AtanIndex_exact : atIdx q11EdgeS004G039082P04AtanReduced = q11EdgeS004G039082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P04AtanReduced = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt12 : (1 : Int) * 7549435935350000000000 ≤ (6325287372691332078811 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43052863046180656630488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt24 : (3 : Int) * 7549435935350000000000 ≤ (6325287372691332078811 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27953991175480656630488 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt36 : (5 : Int) * 7549435935350000000000 ≤ (6325287372691332078811 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12855119304780656630488 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P04AtanIndex]
theorem q11EdgeS004G039082P04AtanRatio_exact : (q11EdgeS004G039082P04AtanReduced - (q11EdgeS004G039082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P04AtanReduced * ((q11EdgeS004G039082P04AtanIndex : Rat) / 4)) = q11EdgeS004G039082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P04AtanReduced = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6325287372691332078811 : Int) * 4 - (3 : Int) * 7549435935350000000000) * (7549435935350000000000 : Int) = (663210421178832078811 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P04AtanReduced - ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (663210421178832078811) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6325287372691332078811 : Int) * (3 : Int) * (30197743741400000000000 : Int) = (18975862118073996236433 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P04AtanReduced * ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (18975862118073996236433) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30197743741400000000000 + (18975862118073996236433 : Int) * 1) * (30197743741400000000000 : Int) = (49173605859473996236433 : Int) * 1 * 30197743741400000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P04AtanReduced * ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (49173605859473996236433) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49173605859473996236433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49173605859473996236433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663210421178832078811 : Int) * 30197743741400000000000 * (49173605859473996236433 : Int) = (2652841684715328315244 : Int) * 7549435935350000000000 * (49173605859473996236433 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P04AtanReduced - ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P04AtanReduced * ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2652841684715328315244) (49173605859473996236433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P04AtanRatio = N3.frac (2652841684715328315244) (49173605859473996236433) := rfl
  have hInt35 : (49173605859473996236433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49173605859473996236433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2652841684715328315244 : Int) * 49173605859473996236433 = (2652841684715328315244 : Int) * 49173605859473996236433 := rfl
  have hBridge38 : ((q11EdgeS004G039082P04AtanReduced - ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P04AtanReduced * ((q11EdgeS004G039082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P04AtanDown_exact : rdn q11EdgeS004G039082P04AtanRatio = q11EdgeS004G039082P04AtanDown := by
  have hBridge1 : q11EdgeS004G039082P04AtanRatio = N3.frac (2652841684715328315244) (49173605859473996236433) := rfl
  have hInt2 : 0 < (49173605859473996236433 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59316989836 : Int) * 49173605859473996236433 ≤ (2652841684715328315244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27487736009395600722356 rfl
  have hInt4 : (2652841684715328315244 : Int) * 1099511627776 < ((59316989836 : Int)+1) * 49173605859473996236433 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21685869850078395514076 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P04AtanRatio) = N3.frac (59316989836) 1099511627776 := root129_rdn_cert (59316989836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59316989836 : Int) * 274877906944 = (14829247459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P04AtanRatio) = q11EdgeS004G039082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P04AtanUp_exact : rup q11EdgeS004G039082P04AtanRatio = q11EdgeS004G039082P04AtanUp := by
  have hBridge1 : q11EdgeS004G039082P04AtanRatio = N3.frac (2652841684715328315244) (49173605859473996236433) := rfl
  have hInt2 : 0 < (49173605859473996236433 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59316989837 : Int)-1) * 49173605859473996236433 < (2652841684715328315244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27487736009395600722355 rfl
  have hInt4 : (2652841684715328315244 : Int) * 1099511627776 ≤ (59316989837 : Int) * 49173605859473996236433 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21685869850078395514077 rfl
  have hBridge5 : (rup q11EdgeS004G039082P04AtanRatio) = N3.frac (59316989837) 1099511627776 := root129_rup_cert (59316989837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P04AtanUp = N3.frac (59316989837) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59316989837 : Int) * 1099511627776 = (59316989837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P04AtanRatio) = q11EdgeS004G039082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P04AtanH0 : Rat := ((8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G039082P04AtanH1 : Rat := ((37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G039082P04AtanH2 : Rat := ((298311846950057613962777704452413664368592709923805541289136760855167933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G039082P04AtanH3 : Rat := ((563913726223234455013569795247536498522864949615 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G039082P04AtanH4 : Rat := ((829157341763255236000367 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G039082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P04AtanP1 : Rat := ((219906580200257956681 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G039082P04AtanP2 : Rat := ((48358904015372484783116971174049272535761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G039082P04AtanP3 : Rat := ((10634441204253085860208394886620530368355814138205989361369241 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G039082P04AtanP4 : Rat := ((2338583597568009031972742147960394955928663387239970056858436270089608319023849121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G039082P04AtanP5 : Rat := ((514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G039082P04AtanP6 : Rat := ((113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G039082P04AtanH6_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 6 0 = q11EdgeS004G039082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P04AtanH5_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 5 1 = q11EdgeS004G039082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-219906580200257956681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH6)) = q11EdgeS004G039082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 5 0 q11EdgeS004G039082P04AtanH6 q11EdgeS004G039082P04AtanH5 q11EdgeS004G039082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_583e275c4ca0965f : q11EdgeS004G039082P04AtanH4 = N3.frac (829157341763255236000367) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanH4_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 4 2 = q11EdgeS004G039082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH4 = N3.frac (829157341763255236000367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_583e275c4ca0965f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-219906580200257956681 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-219906580200257956681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH5) = N3.frac (-219906580200257956681) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-219906580200257956681 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829157341763255236000367 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH5)) = N3.frac (829157341763255236000367) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829157341763255236000367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829157341763255236000367 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH5)) = q11EdgeS004G039082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 4 1 q11EdgeS004G039082P04AtanH5 q11EdgeS004G039082P04AtanH4 q11EdgeS004G039082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe70a972fa9ac730 : q11EdgeS004G039082P04AtanH3 = N3.frac (563913726223234455013569795247536498522864949615) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanH3_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 3 3 = q11EdgeS004G039082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH3 = N3.frac (563913726223234455013569795247536498522864949615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe70a972fa9ac730
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH4 = N3.frac (829157341763255236000367) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_583e275c4ca0965f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-219906580200257956681 : Int) * (829157341763255236000367 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-182337155475093983644492664923367926386101927 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH4) = N3.frac (-182337155475093983644492664923367926386101927) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-182337155475093983644492664923367926386101927 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563913726223234455013569795247536498522864949615 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH4)) = N3.frac (563913726223234455013569795247536498522864949615) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563913726223234455013569795247536498522864949615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563913726223234455013569795247536498522864949615 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH4)) = q11EdgeS004G039082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 3 2 q11EdgeS004G039082P04AtanH4 q11EdgeS004G039082P04AtanH3 q11EdgeS004G039082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2dfb788abe9eb89e : q11EdgeS004G039082P04AtanH2 = N3.frac (298311846950057613962777704452413664368592709923805541289136760855167933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanH2_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 2 4 = q11EdgeS004G039082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH2 = N3.frac (298311846950057613962777704452413664368592709923805541289136760855167933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dfb788abe9eb89e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH3 = N3.frac (563913726223234455013569795247536498522864949615) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe70a972fa9ac730
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-219906580200257956681 : Int) * (563913726223234455013569795247536498522864949615 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-124008339061736016098031766492000108139189486664865276268013917627815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH3) = N3.frac (-124008339061736016098031766492000108139189486664865276268013917627815) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-124008339061736016098031766492000108139189486664865276268013917627815 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298311846950057613962777704452413664368592709923805541289136760855167933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH3)) = N3.frac (298311846950057613962777704452413664368592709923805541289136760855167933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298311846950057613962777704452413664368592709923805541289136760855167933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298311846950057613962777704452413664368592709923805541289136760855167933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH3)) = q11EdgeS004G039082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 2 3 q11EdgeS004G039082P04AtanH3 q11EdgeS004G039082P04AtanH2 q11EdgeS004G039082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42471eca16a0bb20 : q11EdgeS004G039082P04AtanH1 = N3.frac (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanH1_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 1 5 = q11EdgeS004G039082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH1 = N3.frac (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42471eca16a0bb20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH2 = N3.frac (298311846950057613962777704452413664368592709923805541289136760855167933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2dfb788abe9eb89e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219906580200257956681 : Int) * (298311846950057613962777704452413664368592709923805541289136760855167933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-65600738096009921613468431913793219961229158677294249290796705130085561822918016441694310373 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH2) = N3.frac (-65600738096009921613468431913793219961229158677294249290796705130085561822918016441694310373) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-65600738096009921613468431913793219961229158677294249290796705130085561822918016441694310373 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH2)) = N3.frac (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH2)) = q11EdgeS004G039082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 1 4 q11EdgeS004G039082P04AtanH2 q11EdgeS004G039082P04AtanH1 q11EdgeS004G039082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_484577c79d41c697 : q11EdgeS004G039082P04AtanH0 = N3.frac (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanH0_exact : hsum (-q11EdgeS004G039082P04AtanDown ^ 2) 0 6 = q11EdgeS004G039082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge8 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (-219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P04AtanH0 = N3.frac (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_484577c79d41c697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P04AtanH1 = N3.frac (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_42471eca16a0bb20
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-219906580200257956681 : Int) * (37578824104565292952627407889891515196269906756269207662465078798938880857803544313827489198107 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8263830696781974489565350333774393712176956619654127216343358061349281938260197653520892157549382045201507033202867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH1) = N3.frac (-8263830696781974489565350333774393712176956619654127216343358061349281938260197653520892157549382045201507033202867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8263830696781974489565350333774393712176956619654127216343358061349281938260197653520892157549382045201507033202867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH1)) = N3.frac (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P04AtanDown ^ 2)) * q11EdgeS004G039082P04AtanH1)) = q11EdgeS004G039082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P04AtanDown ^ 2) 0 5 q11EdgeS004G039082P04AtanH1 q11EdgeS004G039082P04AtanH0 q11EdgeS004G039082P04AtanH1_exact hBridge33
theorem q11EdgeS004G039082P04AtanP0_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2edee5a495c86224 : q11EdgeS004G039082P04AtanP1 = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP1_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP1 = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2edee5a495c86224
  have hBridge2 : q11EdgeS004G039082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP0 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219906580200257956681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (219906580200257956681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP0 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 0 q11EdgeS004G039082P04AtanP0 q11EdgeS004G039082P04AtanP1 q11EdgeS004G039082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82f5b190c3f7e471 : q11EdgeS004G039082P04AtanP2 = N3.frac (48358904015372484783116971174049272535761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP2_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP2 = N3.frac (48358904015372484783116971174049272535761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_82f5b190c3f7e471
  have hBridge2 : q11EdgeS004G039082P04AtanP1 = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2edee5a495c86224
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219906580200257956681 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (48358904015372484783116971174049272535761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP1 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (48358904015372484783116971174049272535761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48358904015372484783116971174049272535761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (48358904015372484783116971174049272535761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP1 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 1 q11EdgeS004G039082P04AtanP1 q11EdgeS004G039082P04AtanP2 q11EdgeS004G039082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2feb895bb17bb865 : q11EdgeS004G039082P04AtanP3 = N3.frac (10634441204253085860208394886620530368355814138205989361369241) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP3_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP3 = N3.frac (10634441204253085860208394886620530368355814138205989361369241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2feb895bb17bb865
  have hBridge2 : q11EdgeS004G039082P04AtanP2 = N3.frac (48358904015372484783116971174049272535761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_82f5b190c3f7e471
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48358904015372484783116971174049272535761 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10634441204253085860208394886620530368355814138205989361369241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP2 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (10634441204253085860208394886620530368355814138205989361369241) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10634441204253085860208394886620530368355814138205989361369241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10634441204253085860208394886620530368355814138205989361369241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP2 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 2 q11EdgeS004G039082P04AtanP2 q11EdgeS004G039082P04AtanP3 q11EdgeS004G039082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df798cac038999db : q11EdgeS004G039082P04AtanP4 = N3.frac (2338583597568009031972742147960394955928663387239970056858436270089608319023849121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP4_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP4 = N3.frac (2338583597568009031972742147960394955928663387239970056858436270089608319023849121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_df798cac038999db
  have hBridge2 : q11EdgeS004G039082P04AtanP3 = N3.frac (10634441204253085860208394886620530368355814138205989361369241) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2feb895bb17bb865
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10634441204253085860208394886620530368355814138205989361369241 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2338583597568009031972742147960394955928663387239970056858436270089608319023849121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP3 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (2338583597568009031972742147960394955928663387239970056858436270089608319023849121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2338583597568009031972742147960394955928663387239970056858436270089608319023849121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2338583597568009031972742147960394955928663387239970056858436270089608319023849121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP3 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 3 q11EdgeS004G039082P04AtanP3 q11EdgeS004G039082P04AtanP4 q11EdgeS004G039082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7951f7dd07057331 : q11EdgeS004G039082P04AtanP5 = N3.frac (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP5_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP5 = N3.frac (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7951f7dd07057331
  have hBridge2 : q11EdgeS004G039082P04AtanP4 = N3.frac (2338583597568009031972742147960394955928663387239970056858436270089608319023849121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_df798cac038999db
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2338583597568009031972742147960394955928663387239970056858436270089608319023849121 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP4 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP4 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 4 q11EdgeS004G039082P04AtanP4 q11EdgeS004G039082P04AtanP5 q11EdgeS004G039082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5872f9db96d178b4 : q11EdgeS004G039082P04AtanP6 = N3.frac (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanP6_exact : (q11EdgeS004G039082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P04AtanP6 = N3.frac (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5872f9db96d178b4
  have hBridge2 : q11EdgeS004G039082P04AtanP5 = N3.frac (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7951f7dd07057331
  have hBridge3 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14829247459 : Int) * (14829247459 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (219906580200257956681 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P04AtanDown ^ 2) = (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanDown) := pow_two q11EdgeS004G039082P04AtanDown
  have hBridge10 : (q11EdgeS004G039082P04AtanDown ^ 2) = N3.frac (219906580200257956681) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (514269921453597156406907868656038571246558755047170631234276916101455896501087597374451385479097927401 : Int) * (219906580200257956681 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P04AtanP5 * (q11EdgeS004G039082P04AtanDown ^ 2)) = N3.frac (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P04AtanP5 * (q11EdgeS004G039082P04AtanDown ^ 2)) = q11EdgeS004G039082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P04AtanDown ^ 2) 5 q11EdgeS004G039082P04AtanP5 q11EdgeS004G039082P04AtanP6 q11EdgeS004G039082P04AtanP5_exact hBridge19
def q11EdgeS004G039082P04AtanSeries : QI := ⟨((9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457 : Rat) / (3465 * 2 ^ 494)), ((9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS004G039082P04AtanShifted : QI := ⟨((11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Rat) / (330448150634765625 * 2 ^ 494)), ((11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G039082P04AtanPositive : QI := ⟨((11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Rat) / (330448150634765625 * 2 ^ 494)), ((11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS004G039082P04AtanValue : QI := ⟨((191699123889 : Rat) / 274877906944), ((383398247779 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7ece1aefc791bda4 : q11EdgeS004G039082P04AtanSeries.lo = N3.frac (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7662e00d341ed92 : q11EdgeS004G039082P04AtanSeries.hi = N3.frac (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanSeries_exact : atser q11EdgeS004G039082P04AtanRatio = q11EdgeS004G039082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P04AtanRatio q11EdgeS004G039082P04AtanDown q11EdgeS004G039082P04AtanUp q11EdgeS004G039082P04AtanH0 q11EdgeS004G039082P04AtanP6 q11EdgeS004G039082P04AtanSeries
    q11EdgeS004G039082P04AtanDown_exact q11EdgeS004G039082P04AtanUp_exact q11EdgeS004G039082P04AtanH0_exact q11EdgeS004G039082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04AtanDown = N3.frac (14829247459) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082P04AtanUp = N3.frac (59316989837) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P04AtanH0 = N3.frac (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_484577c79d41c697
  have hBridge7 : q11EdgeS004G039082P04AtanP6 = N3.frac (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5872f9db96d178b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14829247459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14829247459 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14829247459 : Int) * (8524733136209897429919614271353576970950404079140519166811208932295614839201604475380881143665965161416983867117616973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (126415377198793722353286070507730167787027196505617778758375917191962849391073086755264959756889527814725332850897915150995521607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) = N3.frac (126415377198793722353286070507730167787027196505617778758375917191962849391073086755264959756889527814725332850897915150995521607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14829247459 : Int) * (113091339726715823015963929670597976121396082481239527529728601774147351447391766141579403101369341589255823756426340916081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1677059462277306372874576820503369744408755531667475678790588414818897503342814320232538597687718028182974946140937150950461901488179 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) = N3.frac (1677059462277306372874576820503369744408755531667475678790588414818897503342814320232538597687718028182974946140937150950461901488179) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677059462277306372874576820503369744408755531667475678790588414818897503342814320232538597687718028182974946140937150950461901488179 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (129004574021331259451890524654105364954519656282113513753122185755299807949447255402502969052901386783305765087764396226958607806783 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat)) = N3.frac (129004574021331259451890524654105364954519656282113513753122185755299807949447255402502969052901386783305765087764396226958607806783) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((126415377198793722353286070507730167787027196505617778758375917191962849391073086755264959756889527814725332850897915150995521607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (129004574021331259451890524654105364954519656282113513753122185755299807949447255402502969052901386783305765087764396226958607806783 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) - ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat))) = N3.frac (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((126415377198793722353286070507730167787027196505617778758375917191962849391073086755264959756889527814725332850897915150995521607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (129004574021331259451890524654105364954519656282113513753122185755299807949447255402502969052901386783305765087764396226958607806783 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (9551675843246513294867692415473460769636003481444883564747213269941846655527128639197581760691551456231934192560507861680957093039184175516512055774647 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) + ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat))) = N3.frac (9551675843246513294867692415473460769636003481444883564747213269941846655527128639197581760691551456231934192560507861680957093039184175516512055774647) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59316989837 : Int) * 274877906944 - (14829247459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G039082P04AtanUp - q11EdgeS004G039082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((9551675843246513294867692415473460769636003481444883564747213269941846655527128639197581760691551456231934192560507861680957093039184175516512055774647 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) + ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P04AtanUp - q11EdgeS004G039082P04AtanDown)) = N3.frac (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P04AtanSeries.lo = N3.frac (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ece1aefc791bda4
  have hBridge52 : q11EdgeS004G039082P04AtanSeries.hi = N3.frac (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7662e00d341ed92
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) - ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat))) = q11EdgeS004G039082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanH0) + ((q11EdgeS004G039082P04AtanDown * q11EdgeS004G039082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P04AtanUp - q11EdgeS004G039082P04AtanDown)) = q11EdgeS004G039082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4589c490b3f7cbfb : q11EdgeS004G039082P04AtanShifted.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f862535b8bd4a4a1 : q11EdgeS004G039082P04AtanShifted.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanShifted_exact : atanS q11EdgeS004G039082P04AtanReduced = q11EdgeS004G039082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P04AtanReduced q11EdgeS004G039082P04AtanRatio q11EdgeS004G039082P04AtanIndex q11EdgeS004G039082P04AtanSeries q11EdgeS004G039082P04AtanShifted
    q11EdgeS004G039082P04AtanIndex_exact q11EdgeS004G039082P04AtanRatio_exact q11EdgeS004G039082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P04AtanSeries.lo = N3.frac (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ece1aefc791bda4
  have hBridge9 : q11EdgeS004G039082P04AtanSeries.hi = N3.frac (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7662e00d341ed92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (9551675843246512400865994447647832768034667628494704429925995234895196346390381354969912671022071516886358655953897453372005034831918322693359954768457 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P04AtanSeries.lo) = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (9551675843407697050367486199521678817273247366983147072893232922989869922097427207729608884168367583638218400859262558472362680657724808773673641889207 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P04AtanSeries.hi) = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P04AtanShifted.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4589c490b3f7cbfb
  have hBridge21 : q11EdgeS004G039082P04AtanShifted.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f862535b8bd4a4a1
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P04AtanSeries.lo) = q11EdgeS004G039082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P04AtanSeries.hi) = q11EdgeS004G039082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b844bd543029ba1 : q11EdgeS004G039082P04AtanPositive.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c9202c5afc61d4 : q11EdgeS004G039082P04AtanPositive.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P04AtanPositive_exact : atanP q11EdgeS004G039082P04AtanMagnitude = q11EdgeS004G039082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P04AtanMagnitude q11EdgeS004G039082P04AtanReduced q11EdgeS004G039082P04AtanShifted q11EdgeS004G039082P04AtanPositive
    q11EdgeS004G039082P04AtanReduced_exact q11EdgeS004G039082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04AtanMagnitude = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hInt5 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (6325287372691332078811 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224148562658667921189 rfl
  have hBridge8 : q11EdgeS004G039082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P04AtanShifted.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4589c490b3f7cbfb
  have hBridge10 : q11EdgeS004G039082P04AtanShifted.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f862535b8bd4a4a1
  have hBridge11 : q11EdgeS004G039082P04AtanPositive.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b844bd543029ba1
  have hBridge12 : q11EdgeS004G039082P04AtanPositive.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02c9202c5afc61d4
  have hInt13 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P04AtanShifted.lo = q11EdgeS004G039082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P04AtanShifted.hi = q11EdgeS004G039082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P04AtanValue_exact : atanI q11EdgeS004G039082P04AtanArgument = q11EdgeS004G039082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P04AtanArgument q11EdgeS004G039082P04AtanMagnitude q11EdgeS004G039082P04AtanPositive q11EdgeS004G039082P04AtanValue
    q11EdgeS004G039082P04AtanMagnitude_exact q11EdgeS004G039082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04AtanArgument = N3.frac (6325287372691332078811) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (6325287372691332078811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6325287372691332078811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P04AtanPositive.lo = N3.frac (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b844bd543029ba1
  have hBridge10 : q11EdgeS004G039082P04AtanPositive.hi = N3.frac (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02c9202c5afc61d4
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (766796495556 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1426120939653950199834119176764273963200381327312088963508581866386572811430919482969131055936245826508744353433664876870183206087454243039114772668234391569838374912 rfl
  have hInt13 : (11786950956135808509632894997925135633383722726998601043590104237938576410874511091877875533195504516860717758487886327590641995672662563107300268724842695072464479737 : Int) * 1099511627776 < ((766796495556 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15475220821041226490380309575162790489016638304459981407939822610335166368272967819713463705180941173598756140840825667399703099738692489126971883331765608430161625087 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P04AtanPositive.lo) = N3.frac (766796495556) 1099511627776 := root129_rdn_cert (766796495556 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((766796495558 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1426214701109616821807129497486106945022387707427842222557278543248821003060518765577526853706264991049384054508820370990852761559710871083141262613991429092270931967 rfl
  have hInt17 : (11786950956151180275692647954816622097423502636792287851062115501201203428880374727368820009987579473761775649355853671861215122485468708589344211190713511909611035143 : Int) * 1099511627776 ≤ (766796495558 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15475127059585559868407299254440957507194631924344228148891125933472918176643368537105067907410922009058116439765670173279033544266435861082945393386008570907729068032 rfl
  have hBridge18 : (rup q11EdgeS004G039082P04AtanPositive.hi) = N3.frac (766796495558) 1099511627776 := root129_rup_cert (766796495558 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P04AtanValue.lo = N3.frac (191699123889) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G039082P04AtanValue.hi = N3.frac (383398247779) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (766796495556 : Int) * 274877906944 = (191699123889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P04AtanPositive.lo) = q11EdgeS004G039082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (766796495558 : Int) * 549755813888 = (383398247779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P04AtanPositive.hi) = q11EdgeS004G039082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P04 : EV := ⟨⟨((144768213097 : Rat) / 1099511627776), ((144768213101 : Rat) / 1099511627776)⟩, ⟨((696999587975 : Rat) / 2199023255552), ((696999587977 : Rat) / 2199023255552)⟩, ⟨((191699123889 : Rat) / 274877906944), ((383398247779 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G039082P04AtU_exact : edge q11EdgeS004G039082P04U q11EdgeS004G039082Y = q11EdgeS004G039082P04 := by
  refine q11Edge082_exact q11EdgeS004G039082P04U q11EdgeS004G039082Y q11EdgeS004G039082P04LogArgument q11EdgeS004G039082P04AtanArgument q11EdgeS004G039082P04LogValue q11EdgeS004G039082P04AtanValue q11EdgeS004G039082P04
    q11EdgeS004G039082P04LogArgument_exact q11EdgeS004G039082P04AtanArgument_exact q11EdgeS004G039082P04LogValue_exact q11EdgeS004G039082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P04U = N3.frac (6325287372691332078811) (7173642109874103445000) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (6325287372691332078811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6325287372691332078811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P04LogValue.lo = N3.frac (696999587975) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082P04LogValue.hi = N3.frac (696999587977) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (696999587975 : Int) * (2199023255552 : Int) = (696999587975 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) = N3.frac (696999587975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (696999587977 : Int) * (2199023255552 : Int) = (696999587977 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) = N3.frac (696999587977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P04AtanValue.lo = N3.frac (191699123889) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G039082P04AtanValue.hi = N3.frac (383398247779) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((696999587975 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1502023667577 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1502023667577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6325287372691332078811 : Int) * (-1502023667577 : Int) * (15775005826620269042481118576640000 : Int) = (-9500731338008321082173329829410947 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9500731338008321082173329829410947) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (191699123889 : Int) * (3081055825511771297359593472 : Int) = (2261281647910512882150234375 : Int) * 1434728421974820689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.lo) = N3.frac (2261281647910512882150234375) (3081055825511771297359593472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9500731338008321082173329829410947 : Int) * 3081055825511771297359593472 + (2261281647910512882150234375 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (2077030699293504874435870170589053 : Int) * 15775005826620269042481118576640000 * 3081055825511771297359593472 := rfl
  have hBridge57 : ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.lo)) = N3.frac (2077030699293504874435870170589053) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((696999587977 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1502023667575 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1502023667575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (631000233064810761699244743065600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6325287372691332078811 : Int) * (-1502023667575 : Int) * (631000233064810761699244743065600 : Int) = (-380029253519826820297117886610133 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) - (1 : Rat))) = N3.frac (-380029253519826820297117886610133) (631000233064810761699244743065600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (383398247779 : Int) * (6162111651023542594719186944 : Int) = (4522563295832821757949453125 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.hi) = N3.frac (4522563295832821757949453125) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (631000233064810761699244743065600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (631000233064810761699244743065600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-380029253519826820297117886610133 : Int) * 6162111651023542594719186944 + (4522563295832821757949453125 : Int) * 631000233064810761699244743065600) * (631000233064810761699244743065600 : Int) = (83081227973454127716906113389867 : Int) * 631000233064810761699244743065600 * 6162111651023542594719186944 := rfl
  have hBridge77 : ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.hi)) = N3.frac (83081227973454127716906113389867) (631000233064810761699244743065600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (144768213097 : Int) * 15775005826620269042481118576640000 ≤ (2077030699293504874435870170589053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6345373633795381285427618542256128 rfl
  have hInt80 : (2077030699293504874435870170589053 : Int) * 1099511627776 < ((144768213097 : Int)+1) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9429632192824887757053500034383871 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.lo))) = N3.frac (144768213097) 1099511627776 := root129_rdn_cert (144768213097 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (631000233064810761699244743065600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((144768213101 : Int)-1) * 631000233064810761699244743065600 < (83081227973454127716906113389867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245303222432058174682766394785791 rfl
  have hInt84 : (83081227973454127716906113389867 : Int) * 1099511627776 ≤ (144768213101 : Int) * 631000233064810761699244743065600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385697010632752587016478348279808 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.hi))) = N3.frac (144768213101) 1099511627776 := root129_rup_cert (144768213101 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P04.g.lo = N3.frac (144768213097) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (144768213097 : Int) * 1099511627776 = (144768213097 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.lo))) = q11EdgeS004G039082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P04.g.hi = N3.frac (144768213101) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (144768213101 : Int) * 1099511627776 = (144768213101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P04AtanValue.hi))) = q11EdgeS004G039082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P04.l.lo = N3.frac (696999587975) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (696999587975 : Int) * 2199023255552 = (696999587975 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.lo) = q11EdgeS004G039082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P04.l.hi = N3.frac (696999587977) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (696999587977 : Int) * 2199023255552 = (696999587977 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P04LogValue.hi) = q11EdgeS004G039082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P04.a.lo = N3.frac (191699123889) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (191699123889 : Int) * 274877906944 = (191699123889 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G039082P04AtanValue.lo = q11EdgeS004G039082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P04.a.hi = N3.frac (383398247779) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (383398247779 : Int) * 549755813888 = (383398247779 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G039082P04AtanValue.hi = q11EdgeS004G039082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P04_exact : edge (q11EdgeS004G039082X - pinnedEdge 4) q11EdgeS004G039082Y = q11EdgeS004G039082P04 := by
  rw [q11EdgeS004G039082P04U_exact]
  exact q11EdgeS004G039082P04AtU_exact

end Li2Lean.P0.Q11Data
end
