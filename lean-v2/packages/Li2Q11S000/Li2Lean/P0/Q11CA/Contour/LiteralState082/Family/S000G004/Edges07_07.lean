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
def q11EdgeS000G004082P07U : Rat := ((8008655056218067627 : Rat) / 6250074454032255625)
def q11EdgeS000G004082P07LogArgument : Rat := ((64140996086928168212235122713945411129 : Rat) / 39063430680946598231621647925344140625)
def q11EdgeS000G004082P07AtanArgument : Rat := ((8008655056218067627 : Rat) / 49399164375000000)
theorem q11EdgeS000G004082P07U_exact : q11EdgeS000G004082X - pinnedEdge 7 = q11EdgeS000G004082P07U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (36 : Int) * 50000595632258045000) * (6250074454032255625 : Int) = (8008655056218067627 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 7) = N3.frac (8008655056218067627) (6250074454032255625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P07U = N3.frac (8008655056218067627) (6250074454032255625) := rfl
  have hInt9 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8008655056218067627 : Int) * 6250074454032255625 = (8008655056218067627 : Int) * 6250074454032255625 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 7) = q11EdgeS000G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P07LogArgument_exact : q11EdgeS000G004082P07U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P07LogArgument := by
  have hBridge1 : q11EdgeS000G004082P07U = N3.frac (8008655056218067627) (6250074454032255625) := rfl
  have hInt2 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8008655056218067627 : Int) * (8008655056218067627 : Int) * (39063430680946598231621647925344140625 : Int) = (64138555809487219943094497713945411129 : Int) * 6250074454032255625 * 6250074454032255625 := rfl
  have hBridge6 : (q11EdgeS000G004082P07U * q11EdgeS000G004082P07U) = N3.frac (64138555809487219943094497713945411129) (39063430680946598231621647925344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07U ^ 2) = (q11EdgeS000G004082P07U * q11EdgeS000G004082P07U) := pow_two q11EdgeS000G004082P07U
  have hBridge8 : (q11EdgeS000G004082P07U ^ 2) = N3.frac (64138555809487219943094497713945411129) (39063430680946598231621647925344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((64138555809487219943094497713945411129 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 39063430680946598231621647925344140625) * (39063430680946598231621647925344140625 : Int) = (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P07U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P07LogArgument = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := rfl
  have hInt23 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 = (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 := rfl
  have hBridge26 : ((q11EdgeS000G004082P07U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P07AtanArgument_exact : q11EdgeS000G004082P07U / q11EdgeS000G004082Y = q11EdgeS000G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P07U = N3.frac (8008655056218067627) (6250074454032255625) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8008655056218067627 : Int) * 10000119126451609 * (49399164375000000 : Int) = (8008655056218067627 : Int) * 6250074454032255625 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P07U / q11EdgeS000G004082Y) = N3.frac (8008655056218067627) (49399164375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P07AtanArgument = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hInt10 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8008655056218067627 : Int) * 49399164375000000 = (8008655056218067627 : Int) * 49399164375000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P07U / q11EdgeS000G004082Y) = q11EdgeS000G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P07LogK : Int := 1
def q11EdgeS000G004082P07LogDown : Rat := ((902682762181 : Rat) / 1099511627776)
def q11EdgeS000G004082P07LogUp : Rat := ((451341381091 : Rat) / 549755813888)
def q11EdgeS000G004082P07LogY : Rat := ((-196828865595 : Rat) / 2002194389957)
theorem q11EdgeS000G004082P07LogK_exact : logRed q11EdgeS000G004082P07LogArgument = q11EdgeS000G004082P07LogK := by
  have hBridge1 : q11EdgeS000G004082P07LogArgument = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := rfl
  have hInt2 : (39063430680946598231621647925344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15241740944687677619296918825963532531 : Int) * 64140996086928168212235122713945411129 + (25026487158180525265327247350798874460 : Int) * 39063430680946598231621647925344140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P07LogArgument.num = (64140996086928168212235122713945411129 : Int) ∧ q11EdgeS000G004082P07LogArgument.den = (39063430680946598231621647925344140625 : Nat) := N3.canonical hInt2 (-15241740944687677619296918825963532531) (25026487158180525265327247350798874460) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 64140996086928168212235122713945411129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64140996086928168212235122713945411129 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64140996086928168212235122713945411129 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39063430680946598231621647925344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39063430680946598231621647925344140625 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39063430680946598231621647925344140625 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78126861361893196463243295850688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64140996086928168212235122713945411129 : Int) * 1 * (78126861361893196463243295850688281250 : Int) = (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P07LogArgument / pow2z (1 : Int)) = N3.frac (64140996086928168212235122713945411129) (78126861361893196463243295850688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (78126861361893196463243295850688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78126861361893196463243295850688281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64140996086928168212235122713945411129 : Int) * 3 ≤ (4 : Int) * 78126861361893196463243295850688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120084457186788281216267815260916891613 rfl
  have hBridge42 : (q11EdgeS000G004082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (78126861361893196463243295850688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78126861361893196463243295850688281249 rfl
  have hInt45 : (2 : Int) * 78126861361893196463243295850688281250 ≤ (64140996086928168212235122713945411129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36169265536998111710218776440459670887 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64140996086928168212235122713945411129 : Int) - (Nat.log2 39063430680946598231621647925344140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G004082P07LogDown_exact : rdn (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK) = q11EdgeS000G004082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogArgument = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := rfl
  have hInt10 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78126861361893196463243295850688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64140996086928168212235122713945411129 : Int) * 1 * (78126861361893196463243295850688281250 : Int) = (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK) = N3.frac (64140996086928168212235122713945411129) (78126861361893196463243295850688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78126861361893196463243295850688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902682762181 : Int) * 78126861361893196463243295850688281250 ≤ (64140996086928168212235122713945411129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26642587668821278119755936894944512854 rfl
  have hInt18 : (64140996086928168212235122713945411129 : Int) * 1099511627776 < ((902682762181 : Int)+1) * 78126861361893196463243295850688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51484273693071918343487358955743768395 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK)) = N3.frac (902682762181) 1099511627776 := root129_rdn_cert (902682762181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P07LogDown = N3.frac (902682762181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902682762181 : Int) * 1099511627776 = (902682762181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK)) = q11EdgeS000G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P07LogUp_exact : rup (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK) = q11EdgeS000G004082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogArgument = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := rfl
  have hInt10 : (39063430680946598231621647925344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78126861361893196463243295850688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64140996086928168212235122713945411129 : Int) * 1 * (78126861361893196463243295850688281250 : Int) = (64140996086928168212235122713945411129 : Int) * 39063430680946598231621647925344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK) = N3.frac (64140996086928168212235122713945411129) (78126861361893196463243295850688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78126861361893196463243295850688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902682762182 : Int)-1) * 78126861361893196463243295850688281250 < (64140996086928168212235122713945411129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26642587668821278119755936894944512853 rfl
  have hInt18 : (64140996086928168212235122713945411129 : Int) * 1099511627776 ≤ (902682762182 : Int) * 78126861361893196463243295850688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51484273693071918343487358955743768396 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK)) = N3.frac (902682762182) 1099511627776 := root129_rup_cert (902682762182 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P07LogUp = N3.frac (451341381091) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902682762182 : Int) * 549755813888 = (451341381091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P07LogArgument / pow2z q11EdgeS000G004082P07LogK)) = q11EdgeS000G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P07LogY_exact : logCoordinate q11EdgeS000G004082P07LogDown = q11EdgeS000G004082P07LogY := by
  have hBridge1 : q11EdgeS000G004082P07LogDown = N3.frac (902682762181) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902682762181 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196828865595 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P07LogDown - (1 : Rat)) = N3.frac (-196828865595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902682762181 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002194389957 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P07LogDown + (1 : Rat)) = N3.frac (2002194389957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196828865595 : Int) * 1099511627776 * (2002194389957 : Int) = (-196828865595 : Int) * 1099511627776 * (2002194389957 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P07LogDown - (1 : Rat)) / (q11EdgeS000G004082P07LogDown + (1 : Rat))) = N3.frac (-196828865595) (2002194389957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P07LogDown = ((q11EdgeS000G004082P07LogDown - (1 : Rat)) / (q11EdgeS000G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P07LogDown = N3.frac (-196828865595) (2002194389957) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt23 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196828865595 : Int) * 2002194389957 = (-196828865595 : Int) * 2002194389957 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P07LogDown = q11EdgeS000G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P07LogH0 : Rat := ((79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148 : Rat) / 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173)
def q11EdgeS000G004082P07LogH1 : Rat := ((20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197 : Rat) / 59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831)
def q11EdgeS000G004082P07LogH2 : Rat := ((4995032882203401745963517036865589119527905347759532633361796748462936823648 : Rat) / 24802654895158075150747241873208169929561011152165610312195188480598906073865)
def q11EdgeS000G004082P07LogH3 : Rat := ((178112938523505543027415138168797936024983498519111 : Rat) / 1237415882126730960000856203032031296187195418407677)
def q11EdgeS000G004082P07LogH4 : Rat := ((44445280547910848379416564 : Rat) / 396869455142353054863723051)
def q11EdgeS000G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P07LogP1 : Rat := ((38741602331414574704025 : Rat) / 4008782375175283382461849)
def q11EdgeS000G004082P07LogP2 : Rat := ((1500911751205467210200829022349767416351200625 : Rat) / 16070336131515986493517613026390016833599940498801)
def q11EdgeS000G004082P07LogP3 : Rat := ((58147726199749260575684155636029051587369806584810044819562770015625 : Rat) / 64422480247163831560382446423917324492366262732897689122584905144412743049)
def q11EdgeS000G004082P07LogP4 : Rat := ((2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625 : Rat) / 258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601)
def q11EdgeS000G004082P07LogP5 : Rat := ((87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625 : Rat) / 1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249)
def q11EdgeS000G004082P07LogP6 : Rat := ((3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625 : Rat) / 4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401)
theorem q11EdgeS000G004082P07LogH6_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 6 0 = q11EdgeS000G004082P07LogH6 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P07LogH5_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 5 1 = q11EdgeS000G004082P07LogH5 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008782375175283382461849 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH6)) = q11EdgeS000G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 5 0 q11EdgeS000G004082P07LogH6 q11EdgeS000G004082P07LogH5 q11EdgeS000G004082P07LogH6_exact hBridge32
theorem q11EdgeS000G004082P07LogH4_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 4 2 = q11EdgeS000G004082P07LogH4 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH4 = N3.frac (44445280547910848379416564) (396869455142353054863723051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44096606126928117207080339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (1 : Int) * (44096606126928117207080339 : Int) = (38741602331414574704025 : Int) * 4008782375175283382461849 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH5) = N3.frac (38741602331414574704025) (44096606126928117207080339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44096606126928117207080339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396869455142353054863723051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44096606126928117207080339 + (38741602331414574704025 : Int) * 9) * (396869455142353054863723051 : Int) = (44445280547910848379416564 : Int) * 9 * 44096606126928117207080339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH5)) = N3.frac (44445280547910848379416564) (396869455142353054863723051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396869455142353054863723051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396869455142353054863723051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44445280547910848379416564 : Int) * 396869455142353054863723051 = (44445280547910848379416564 : Int) * 396869455142353054863723051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH5)) = q11EdgeS000G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 4 1 q11EdgeS000G004082P07LogH5 q11EdgeS000G004082P07LogH4 q11EdgeS000G004082P07LogH5_exact hBridge32
theorem q11EdgeS000G004082P07LogH3_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 3 3 = q11EdgeS000G004082P07LogH3 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH3 = N3.frac (178112938523505543027415138168797936024983498519111) (1237415882126730960000856203032031296187195418407677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH4 = N3.frac (44445280547910848379416564) (396869455142353054863723051) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396869455142353054863723051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176773697446675851428693743290290185169599345486811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (44445280547910848379416564 : Int) * (176773697446675851428693743290290185169599345486811 : Int) = (191320153832813085531627839786821550769164718900 : Int) * 4008782375175283382461849 * 396869455142353054863723051 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH4) = N3.frac (191320153832813085531627839786821550769164718900) (176773697446675851428693743290290185169599345486811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176773697446675851428693743290290185169599345486811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237415882126730960000856203032031296187195418407677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176773697446675851428693743290290185169599345486811 + (191320153832813085531627839786821550769164718900 : Int) * 7) * (1237415882126730960000856203032031296187195418407677 : Int) = (178112938523505543027415138168797936024983498519111 : Int) * 7 * 176773697446675851428693743290290185169599345486811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH4)) = N3.frac (178112938523505543027415138168797936024983498519111) (1237415882126730960000856203032031296187195418407677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237415882126730960000856203032031296187195418407677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237415882126730960000856203032031296187195418407677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178112938523505543027415138168797936024983498519111 : Int) * 1237415882126730960000856203032031296187195418407677 = (178112938523505543027415138168797936024983498519111 : Int) * 1237415882126730960000856203032031296187195418407677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH4)) = q11EdgeS000G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 3 2 q11EdgeS000G004082P07LogH4 q11EdgeS000G004082P07LogH3 q11EdgeS000G004082P07LogH4_exact hBridge32
theorem q11EdgeS000G004082P07LogH2_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 2 4 = q11EdgeS000G004082P07LogH2 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH2 = N3.frac (4995032882203401745963517036865589119527905347759532633361796748462936823648) (24802654895158075150747241873208169929561011152165610312195188480598906073865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH3 = N3.frac (178112938523505543027415138168797936024983498519111) (1237415882126730960000856203032031296187195418407677) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1237415882126730960000856203032031296187195418407677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4960530979031615030149448374641633985912202230433122062439037696119781214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (178112938523505543027415138168797936024983498519111 : Int) * (4960530979031615030149448374641633985912202230433122062439037696119781214773 : Int) = (6900380634357343162813732444791026723140623465282114184551810468631121775 : Int) * 4008782375175283382461849 * 1237415882126730960000856203032031296187195418407677 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH3) = N3.frac (6900380634357343162813732444791026723140623465282114184551810468631121775) (4960530979031615030149448374641633985912202230433122062439037696119781214773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4960530979031615030149448374641633985912202230433122062439037696119781214773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24802654895158075150747241873208169929561011152165610312195188480598906073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4960530979031615030149448374641633985912202230433122062439037696119781214773 + (6900380634357343162813732444791026723140623465282114184551810468631121775 : Int) * 5) * (24802654895158075150747241873208169929561011152165610312195188480598906073865 : Int) = (4995032882203401745963517036865589119527905347759532633361796748462936823648 : Int) * 5 * 4960530979031615030149448374641633985912202230433122062439037696119781214773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH3)) = N3.frac (4995032882203401745963517036865589119527905347759532633361796748462936823648) (24802654895158075150747241873208169929561011152165610312195188480598906073865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24802654895158075150747241873208169929561011152165610312195188480598906073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24802654895158075150747241873208169929561011152165610312195188480598906073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4995032882203401745963517036865589119527905347759532633361796748462936823648 : Int) * 24802654895158075150747241873208169929561011152165610312195188480598906073865 = (4995032882203401745963517036865589119527905347759532633361796748462936823648 : Int) * 24802654895158075150747241873208169929561011152165610312195188480598906073865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH3)) = q11EdgeS000G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 2 3 q11EdgeS000G004082P07LogH3 q11EdgeS000G004082P07LogH2 q11EdgeS000G004082P07LogH3_exact hBridge32
theorem q11EdgeS000G004082P07LogH1_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 1 5 = q11EdgeS000G004082P07LogH1 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH1 = N3.frac (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197) (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH2 = N3.frac (4995032882203401745963517036865589119527905347759532633361796748462936823648) (24802654895158075150747241873208169929561011152165610312195188480598906073865) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24802654895158075150747241873208169929561011152165610312195188480598906073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (4995032882203401745963517036865589119527905347759532633361796748462936823648 : Int) * (19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277 : Int) = (38703115510932754355256855889014222736159426412648723360679115242989645928376664426166828644156640 : Int) * 4008782375175283382461849 * 24802654895158075150747241873208169929561011152165610312195188480598906073865 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH2) = N3.frac (38703115510932754355256855889014222736159426412648723360679115242989645928376664426166828644156640) (19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277 + (38703115510932754355256855889014222736159426412648723360679115242989645928376664426166828644156640 : Int) * 3) * (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 : Int) = (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197 : Int) * 3 * 19885689160252931549459651099777178910526915824232683516907089476012021510254862675215704636547695277 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH2)) = N3.frac (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197) (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197 : Int) * 59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 = (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197 : Int) * 59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH2)) = q11EdgeS000G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 1 4 q11EdgeS000G004082P07LogH2 q11EdgeS000G004082P07LogH1 q11EdgeS000G004082P07LogH2_exact hBridge32
theorem q11EdgeS000G004082P07LogH0_exact : hsum (q11EdgeS000G004082P07LogY ^ 2) 0 6 = q11EdgeS000G004082P07LogH0 := by
  have hBridge1 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt2 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge6 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge8 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P07LogH0 = N3.frac (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148) (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P07LogH1 = N3.frac (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197) (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831) := rfl
  have hInt19 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38741602331414574704025 : Int) * (20001798506785729812525421667444221578735394103470629686989126821740990448039992668494205122480165197 : Int) * (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) = (258300574554324863039463149986445435650928218123474048838577940858859757555183791465721513178324621176146709189159793605975 : Int) * 4008782375175283382461849 * 59657067480758794648378953299331536731580747472698050550721268428036064530764588025647113909643085831 := rfl
  have hBridge23 : ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH1) = N3.frac (258300574554324863039463149986445435650928218123474048838577940858859757555183791465721513178324621176146709189159793605975) (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 + (258300574554324863039463149986445435650928218123474048838577940858859757555183791465721513178324621176146709189159793605975 : Int) * 1) * (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) = (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148 : Int) * 1 * 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH1)) = N3.frac (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148) (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148 : Int) * 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 = (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148 : Int) * 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P07LogY ^ 2) * q11EdgeS000G004082P07LogH1)) = q11EdgeS000G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 0 5 q11EdgeS000G004082P07LogH1 q11EdgeS000G004082P07LogH0 q11EdgeS000G004082P07LogH1_exact hBridge32
theorem q11EdgeS000G004082P07LogP0_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P07LogP0 := by
  have hBridge1 : q11EdgeS000G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P07LogP1_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P07LogP1 := by
  have hBridge1 : q11EdgeS000G004082P07LogP1 = N3.frac (38741602331414574704025) (4008782375175283382461849) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38741602331414574704025 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 1 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP0 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38741602331414574704025 : Int) * 4008782375175283382461849 = (38741602331414574704025 : Int) * 4008782375175283382461849 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP0 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 0 q11EdgeS000G004082P07LogP0 q11EdgeS000G004082P07LogP1 q11EdgeS000G004082P07LogP0_exact hBridge19
theorem q11EdgeS000G004082P07LogP2_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P07LogP2 := by
  have hBridge1 : q11EdgeS000G004082P07LogP2 = N3.frac (1500911751205467210200829022349767416351200625) (16070336131515986493517613026390016833599940498801) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP1 = N3.frac (38741602331414574704025) (4008782375175283382461849) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16070336131515986493517613026390016833599940498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38741602331414574704025 : Int) * (38741602331414574704025 : Int) * (16070336131515986493517613026390016833599940498801 : Int) = (1500911751205467210200829022349767416351200625 : Int) * 4008782375175283382461849 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP1 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (1500911751205467210200829022349767416351200625) (16070336131515986493517613026390016833599940498801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16070336131515986493517613026390016833599940498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16070336131515986493517613026390016833599940498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1500911751205467210200829022349767416351200625 : Int) * 16070336131515986493517613026390016833599940498801 = (1500911751205467210200829022349767416351200625 : Int) * 16070336131515986493517613026390016833599940498801 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP1 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 1 q11EdgeS000G004082P07LogP1 q11EdgeS000G004082P07LogP2 q11EdgeS000G004082P07LogP1_exact hBridge19
theorem q11EdgeS000G004082P07LogP3_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P07LogP3 := by
  have hBridge1 : q11EdgeS000G004082P07LogP3 = N3.frac (58147726199749260575684155636029051587369806584810044819562770015625) (64422480247163831560382446423917324492366262732897689122584905144412743049) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP2 = N3.frac (1500911751205467210200829022349767416351200625) (16070336131515986493517613026390016833599940498801) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (16070336131515986493517613026390016833599940498801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64422480247163831560382446423917324492366262732897689122584905144412743049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1500911751205467210200829022349767416351200625 : Int) * (38741602331414574704025 : Int) * (64422480247163831560382446423917324492366262732897689122584905144412743049 : Int) = (58147726199749260575684155636029051587369806584810044819562770015625 : Int) * 16070336131515986493517613026390016833599940498801 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP2 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (58147726199749260575684155636029051587369806584810044819562770015625) (64422480247163831560382446423917324492366262732897689122584905144412743049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64422480247163831560382446423917324492366262732897689122584905144412743049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64422480247163831560382446423917324492366262732897689122584905144412743049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58147726199749260575684155636029051587369806584810044819562770015625 : Int) * 64422480247163831560382446423917324492366262732897689122584905144412743049 = (58147726199749260575684155636029051587369806584810044819562770015625 : Int) * 64422480247163831560382446423917324492366262732897689122584905144412743049 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP2 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 2 q11EdgeS000G004082P07LogP2 q11EdgeS000G004082P07LogP3 q11EdgeS000G004082P07LogP2_exact hBridge19
theorem q11EdgeS000G004082P07LogP4_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P07LogP4 := by
  have hBridge1 : q11EdgeS000G004082P07LogP4 = N3.frac (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625) (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP3 = N3.frac (58147726199749260575684155636029051587369806584810044819562770015625) (64422480247163831560382446423917324492366262732897689122584905144412743049) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (64422480247163831560382446423917324492366262732897689122584905144412743049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58147726199749260575684155636029051587369806584810044819562770015625 : Int) * (38741602331414574704025 : Int) * (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 : Int) = (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625 : Int) * 64422480247163831560382446423917324492366262732897689122584905144412743049 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP3 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625) (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625 : Int) * 258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 = (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625 : Int) * 258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP3 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 3 q11EdgeS000G004082P07LogP3 q11EdgeS000G004082P07LogP4 q11EdgeS000G004082P07LogP3_exact hBridge19
theorem q11EdgeS000G004082P07LogP5_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P07LogP5 := by
  have hBridge1 : q11EdgeS000G004082P07LogP5 = N3.frac (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625) (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP4 = N3.frac (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625) (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2252736084906662301513439473640926752495654128633231275566906605630071626331011879000390625 : Int) * (38741602331414574704025 : Int) * (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 : Int) = (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625 : Int) * 258255703379908201941034429867236089747102802912112772946845317870285993639673541236567592682437601 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP4 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625) (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625 : Int) * 1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 = (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625 : Int) * 1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP4 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 4 q11EdgeS000G004082P07LogP4 q11EdgeS000G004082P07LogP5 q11EdgeS000G004082P07LogP4_exact hBridge19
theorem q11EdgeS000G004082P07LogP6_exact : (q11EdgeS000G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P07LogP6 := by
  have hBridge1 : q11EdgeS000G004082P07LogP6 = N3.frac (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625) (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401) := rfl
  have hBridge2 : q11EdgeS000G004082P07LogP5 = N3.frac (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625) (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249) := rfl
  have hBridge3 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hInt4 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge8 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge10 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge9.trans hBridge8
  have hInt11 : (1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87274605559081689533389508333235300410830333054769556870041863432984804162476395132195953033825892931218759765625 : Int) * (38741602331414574704025 : Int) * (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 : Int) = (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625 : Int) * 1035290911997871862287653890556020329145939686830257183011414580159352553131981722348454054601886441989625995820037705584249 * 4008782375175283382461849 := rfl
  have hBridge15 : (q11EdgeS000G004082P07LogP5 * (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625) (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625 : Int) * 4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 = (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625 : Int) * 4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 := rfl
  have hBridge19 : (q11EdgeS000G004082P07LogP5 * (q11EdgeS000G004082P07LogY ^ 2)) = q11EdgeS000G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07LogY ^ 2) 5 q11EdgeS000G004082P07LogP5 q11EdgeS000G004082P07LogP6 q11EdgeS000G004082P07LogP5_exact hBridge19
def q11EdgeS000G004082P07LogPositive : QI := ⟨((545244486217 : Rat) / 1099511627776), ((545244486219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P07LogPositive_exact : logPos q11EdgeS000G004082P07LogArgument q11EdgeS000G004082P07LogK = q11EdgeS000G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P07LogArgument q11EdgeS000G004082P07LogK q11EdgeS000G004082P07LogDown q11EdgeS000G004082P07LogUp q11EdgeS000G004082P07LogY q11EdgeS000G004082P07LogH0 q11EdgeS000G004082P07LogP6 q11EdgeS000G004082P07LogPositive
    q11EdgeS000G004082P07LogDown_exact q11EdgeS000G004082P07LogUp_exact q11EdgeS000G004082P07LogY_exact q11EdgeS000G004082P07LogH0_exact q11EdgeS000G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07LogDown = N3.frac (902682762181) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P07LogUp = N3.frac (451341381091) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G004082P07LogY = N3.frac (-196828865595) (2002194389957) := rfl
  have hBridge7 : q11EdgeS000G004082P07LogH0 = N3.frac (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148) (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173) := rfl
  have hBridge8 : q11EdgeS000G004082P07LogP6 = N3.frac (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625) (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902682762181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902682762180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002194389957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002194389956 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196828865595 : Int) * 1 < (0 : Int) * 2002194389957 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196828865594 rfl
  have hBridge16 : q11EdgeS000G004082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P07LogY) = N3.frac (196828865595) (2002194389957) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196828865595) (2002194389957))
  have hInt18 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196828865595 : Int) * (79975700798390458259188812722800010779888284104053277140717500613129006348717776412296683717523580654377348387332063123593148 : Int) * (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) = (-15741526463312329701028332493143629313859182201031877481049570830045899283007672914043205264700673802863581254142672653187771601154943060 : Int) * 2002194389957 * 79717400223836133396149349572813565344237355885929803091878922672270146591162592620830962204345256033201201678142903329987173 := rfl
  have hBridge22 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0) = N3.frac (-15741526463312329701028332493143629313859182201031877481049570830045899283007672914043205264700673802863581254142672653187771601154943060) (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15741526463312329701028332493143629313859182201031877481049570830045899283007672914043205264700673802863581254142672653187771601154943060 : Int) * (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) = (-31483052926624659402056664986287258627718364402063754962099141660091798566015345828086410529401347605727162508285345306375543202309886120 : Int) * 1 * 159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) = N3.frac (-31483052926624659402056664986287258627718364402063754962099141660091798566015345828086410529401347605727162508285345306375543202309886120) (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8309619202392656457690333678411865920248231417133909149699149465380965005693323487478742396388711450438723633292590585417183039899503907666534619313062784284757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196828865595 : Int) * (3381158062201006585214736189462914534940000984458668561334924183596885762150663157993941026727014823409562296382207870684236562744140625 : Int) * (8309619202392656457690333678411865920248231417133909149699149465380965005693323487478742396388711450438723633292590585417183039899503907666534619313062784284757 : Int) = (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 2002194389957 * 4150255961196214051934173525800876598129749584831015524844659630151738348337819604247951488552204646046615100680905930790497317757191044936497816401 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) = N3.frac (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875) (8309619202392656457690333678411865920248231417133909149699149465380965005693323487478742396388711450438723633292590585417183039899503907666534619313062784284757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002194389957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196828865595 : Int) * (-196828865595 : Int) * (4008782375175283382461849 : Int) = (38741602331414574704025 : Int) * 2002194389957 * 2002194389957 := rfl
  have hBridge37 : (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) = N3.frac (38741602331414574704025) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P07LogY ^ 2) = (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogY) := pow_two q11EdgeS000G004082P07LogY
  have hBridge39 : (q11EdgeS000G004082P07LogY ^ 2) = N3.frac (38741602331414574704025) (4008782375175283382461849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008782375175283382461849 - (38741602331414574704025 : Int) * 1) * (4008782375175283382461849 : Int) = (3970040772843868807757824 : Int) * 1 * 4008782375175283382461849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2)) = N3.frac (3970040772843868807757824) (4008782375175283382461849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8309619202392656457690333678411865920248231417133909149699149465380965005693323487478742396388711450438723633292590585417183039899503907666534619313062784284757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008782375175283382461849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8229313530361630725520110710733599439322593520129965804981123708324420687519816872804603731343804441659981293836939073560826398764213885498840220589700973330432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3970040772843868807757824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 4008782375175283382461849 * (8229313530361630725520110710733599439322593520129965804981123708324420687519816872804603731343804441659981293836939073560826398764213885498840220589700973330432 : Int) = (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 8309619202392656457690333678411865920248231417133909149699149465380965005693323487478742396388711450438723633292590585417183039899503907666534619313062784284757 * (3970040772843868807757824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))) = N3.frac (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875) (8229313530361630725520110710733599439322593520129965804981123708324420687519816872804603731343804441659981293836939073560826398764213885498840220589700973330432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8229313530361630725520110710733599439322593520129965804981123708324420687519816872804603731343804441659981293836939073560826398764213885498840220589700973330432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * (4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 : Int) = (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 1 * 8229313530361630725520110710733599439322593520129965804981123708324420687519816872804603731343804441659981293836939073560826398764213885498840220589700973330432 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2)))) = N3.frac (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875) (4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G004082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G004082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G004082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451341381091 : Int) * 1099511627776 - (902682762181 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902682762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902682762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902682762181 : Int) = (1 : Int) * 1099511627776 * (902682762181 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) / q11EdgeS000G004082P07LogDown) = N3.frac (1) (902682762181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31483052926624659402056664986287258627718364402063754962099141660091798566015345828086410529401347605727162508285345306375543202309886120 : Int) * 4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 - (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561) * (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) = (-62494501886201938484217753576960957859836869938131978621259136147375407322413049408407217157791185155281061342080770170426274880760428489233117213506569620360815 : Int) * 159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 * 4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) = N3.frac (-62494501886201938484217753576960957859836869938131978621259136147375407322413049408407217157791185155281061342080770170426274880760428489233117213506569620360815) (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62494501886201938484217753576960957859836869938131978621259136147375407322413049408407217157791185155281061342080770170426274880760428489233117213506569620360815 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) * (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Int) = (74917950042288813266065461574165577360499696904190300408715072435977255904248040819771351079833988060003055919957709088192124197737173398788692927842672024397255704796710124997 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogK : Rat) * L2.lo)) = N3.frac (74917950042288813266065461574165577360499696904190300408715072435977255904248040819771351079833988060003055919957709088192124197737173398788692927842672024397255704796710124997) (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31483052926624659402056664986287258627718364402063754962099141660091798566015345828086410529401347605727162508285345306375543202309886120 : Int) * 4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 + (665509505780412575034941223649178460234677385159182958091643805912706531338922016864907668174007903432453396872393147728258739093551239451904296875 : Int) * 159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561) * (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) = (-62494501886099450020327570040405576911394896455255838303944621971829294176302492602581023167193989374382264124952172347307926336010276643412710322630976358642065 : Int) * 159609731510121602355436921580801795016499469473439925381269652000712302394395750219863158181146373878002253731808654993452491709370021561 * 4114656765180815362760055355366799719661296760064982902490561854162210343759908436402301865671902220829990646918469536780413199382106942749420110294850486665216 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) = N3.frac (-62494501886099450020327570040405576911394896455255838303944621971829294176302492602581023167193989374382264124952172347307926336010276643412710322630976358642065) (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902682762181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62494501886099450020327570040405576911394896455255838303944621971829294176302492602581023167193989374382264124952172347307926336010276643412710322630976358642065 : Int) * 902682762181 + (1 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) * (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) = (-62494501885748464508924401797154521220652900765756210271028257263921078631316708125146761539865632472502815282919528060028611326409444363849725168394913705685393 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 * 902682762181 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) / q11EdgeS000G004082P07LogDown)) = N3.frac (-62494501885748464508924401797154521220652900765756210271028257263921078631316708125146761539865632472502815282919528060028611326409444363849725168394913705685393) (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62494501885748464508924401797154521220652900765756210271028257263921078631316708125146761539865632472502815282919528060028611326409444363849725168394913705685393 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632) * (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Int) = (74917950042505046507914493189768718869611336611154322057429518853775933527323580669067418229184662513920188918814243369637423744056994889894480139005276427543583366545931682363 : Int) * 316828570918922782932524262363243578413919850525003683491773262770490196469512949602977243656736471003909279812722154332091816352422234591705348492703487473221632 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) / q11EdgeS000G004082P07LogDown)) + ((q11EdgeS000G004082P07LogK : Rat) * L2.hi)) = N3.frac (74917950042505046507914493189768718869611336611154322057429518853775933527323580669067418229184662513920188918814243369637423744056994889894480139005276427543583366545931682363) (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545244486217 : Int) * 151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 ≤ (74917950042288813266065461574165577360499696904190300408715072435977255904248040819771351079833988060003055919957709088192124197737173398788692927842672024397255704796710124997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37206127929094852557054711209393272948257833385317753924671896633906179431416962525349881117094971736541847849631002515461994507567972209523269338901824576332880705071897116672 rfl
  have hInt115 : (74917950042288813266065461574165577360499696904190300408715072435977255904248040819771351079833988060003055919957709088192124197737173398788692927842672024397255704796710124997 : Int) * 1099511627776 < ((545244486217 : Int)+1) * 151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113869507465441539145847254105111149436919707644137280088968155575228016120223047165400833974961527269686255698763274261849242995685122745780565811198639039667119294928102883327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogK : Rat) * L2.lo))) = N3.frac (545244486217) 1099511627776 := root129_rdn_cert (545244486217 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545244486219 : Int)-1) * 151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 < (74917950042505046507914493189768718869611336611154322057429518853775933527323580669067418229184662513920188918814243369637423744056994889894480139005276427543583366545931682363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123881456259268696575249986597500960475527378401186958551588056432825382989249471972159336294925275718146098787104543816171994983786480013498038911765024246875406745432320114687 rfl
  have hInt119 : (74917950042505046507914493189768718869611336611154322057429518853775933527323580669067418229184662513920188918814243369637423744056994889894480139005276427543583366545931682363 : Int) * 1099511627776 ≤ (545244486219 : Int) * 151075635394536391702901965314504422385177541029455034013640052209134195551640009690750715092056499006228103548394276777311237503253094955303835150100463616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27194179135267695127651978717003461909650162628268075462051995776308812562390537718591378797131223288082004761289732961139242519466614941805796238335439369124593254567679885312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) / q11EdgeS000G004082P07LogDown)) + ((q11EdgeS000G004082P07LogK : Rat) * L2.hi))) = N3.frac (545244486219) 1099511627776 := root129_rup_cert (545244486219 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P07LogPositive.lo = N3.frac (545244486217) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G004082P07LogPositive.hi = N3.frac (545244486219) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545244486217 : Int) * 1099511627776 = (545244486217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogK : Rat) * L2.lo))) = q11EdgeS000G004082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545244486219 : Int) * 1099511627776 = (545244486219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P07LogY * q11EdgeS000G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P07LogY) * q11EdgeS000G004082P07LogP6) / ((1 : Rat) - (q11EdgeS000G004082P07LogY ^ 2))))) + ((q11EdgeS000G004082P07LogUp - q11EdgeS000G004082P07LogDown) / q11EdgeS000G004082P07LogDown)) + ((q11EdgeS000G004082P07LogK : Rat) * L2.hi))) = q11EdgeS000G004082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P07LogValue : QI := ⟨((545244486217 : Rat) / 1099511627776), ((545244486219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G004082P07LogValue_exact : logI q11EdgeS000G004082P07LogArgument = q11EdgeS000G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P07LogArgument q11EdgeS000G004082P07LogK q11EdgeS000G004082P07LogPositive q11EdgeS000G004082P07LogValue q11EdgeS000G004082P07LogK_exact q11EdgeS000G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07LogArgument = N3.frac (64140996086928168212235122713945411129) (39063430680946598231621647925344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39063430680946598231621647925344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39063430680946598231621647925344140624 rfl
  have hInt7 : (0 : Int) * 39063430680946598231621647925344140625 < (64140996086928168212235122713945411129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64140996086928168212235122713945411128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P07LogPositive.lo = N3.frac (545244486217) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082P07LogPositive.hi = N3.frac (545244486219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G004082P07LogValue.lo = N3.frac (545244486217) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082P07LogValue.hi = N3.frac (545244486219) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545244486217 : Int) * 1099511627776 = (545244486217 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082P07LogPositive.lo = q11EdgeS000G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545244486219 : Int) * 1099511627776 = (545244486219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G004082P07LogPositive.hi = q11EdgeS000G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P07AtanMagnitude : Rat := ((8008655056218067627 : Rat) / 49399164375000000)
def q11EdgeS000G004082P07AtanReduced : Rat := ((49399164375000000 : Rat) / 8008655056218067627)
def q11EdgeS000G004082P07AtanRatio : Rat := ((49399164375000000 : Rat) / 8008655056218067627)
def q11EdgeS000G004082P07AtanDown : Rat := ((6782032095 : Rat) / 1099511627776)
def q11EdgeS000G004082P07AtanUp : Rat := ((211938503 : Rat) / 34359738368)
def q11EdgeS000G004082P07AtanIndex : Nat := 0
theorem q11EdgeS000G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P07AtanArgument = q11EdgeS000G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P07AtanArgument = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49399164375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49399164374999999 rfl
  have hInt5 : (0 : Int) * 49399164375000000 ≤ (8008655056218067627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8008655056218067627 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P07AtanMagnitude = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hInt8 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8008655056218067627 : Int) * 49399164375000000 = (8008655056218067627 : Int) * 49399164375000000 := rfl
  have hBridge11 : q11EdgeS000G004082P07AtanArgument = q11EdgeS000G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P07AtanMagnitude = q11EdgeS000G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P07AtanMagnitude = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49399164375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49399164374999999 rfl
  have hInt5 : (1 : Int) * 49399164375000000 < (8008655056218067627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7959255891843067626 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49399164375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49399164375000000 * (8008655056218067627 : Int) = (49399164375000000 : Int) * 1 * (8008655056218067627 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P07AtanMagnitude) = N3.frac (49399164375000000) (8008655056218067627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P07AtanReduced = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hInt14 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49399164375000000 : Int) * 8008655056218067627 = (49399164375000000 : Int) * 8008655056218067627 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P07AtanMagnitude) = q11EdgeS000G004082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P07AtanIndex_exact : atIdx q11EdgeS000G004082P07AtanReduced = q11EdgeS000G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P07AtanReduced = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8008655056218067627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8008655056218067626 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49399164375000000 : Int) * 8 < (1 : Int) * 8008655056218067627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7613461741218067626 rfl
  have hBridge13 : q11EdgeS000G004082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P07AtanIndex]
theorem q11EdgeS000G004082P07AtanRatio_exact : (q11EdgeS000G004082P07AtanReduced - (q11EdgeS000G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P07AtanReduced * ((q11EdgeS000G004082P07AtanIndex : Rat) / 4)) = q11EdgeS000G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P07AtanReduced = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49399164375000000 : Int) * 1 - (0 : Int) * 8008655056218067627) * (8008655056218067627 : Int) = (49399164375000000 : Int) * 8008655056218067627 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P07AtanReduced - ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (49399164375000000) (8008655056218067627) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49399164375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8008655056218067627 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P07AtanReduced * ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P07AtanReduced * ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49399164375000000 : Int) * 1 * (8008655056218067627 : Int) = (49399164375000000 : Int) * 8008655056218067627 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P07AtanReduced - ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P07AtanReduced * ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49399164375000000) (8008655056218067627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P07AtanRatio = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hInt35 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8008655056218067627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49399164375000000 : Int) * 8008655056218067627 = (49399164375000000 : Int) * 8008655056218067627 := rfl
  have hBridge38 : ((q11EdgeS000G004082P07AtanReduced - ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P07AtanReduced * ((q11EdgeS000G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P07AtanDown_exact : rdn q11EdgeS000G004082P07AtanRatio = q11EdgeS000G004082P07AtanDown := by
  have hBridge1 : q11EdgeS000G004082P07AtanRatio = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hInt2 : 0 < (8008655056218067627 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6782032095 : Int) * 8008655056218067627 ≤ (49399164375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3675475714805511435 rfl
  have hInt4 : (49399164375000000 : Int) * 1099511627776 < ((6782032095 : Int)+1) * 8008655056218067627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4333179341412556191 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P07AtanRatio) = N3.frac (6782032095) 1099511627776 := root129_rdn_cert (6782032095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6782032095 : Int) * 1099511627776 = (6782032095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P07AtanRatio) = q11EdgeS000G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P07AtanUp_exact : rup q11EdgeS000G004082P07AtanRatio = q11EdgeS000G004082P07AtanUp := by
  have hBridge1 : q11EdgeS000G004082P07AtanRatio = N3.frac (49399164375000000) (8008655056218067627) := rfl
  have hInt2 : 0 < (8008655056218067627 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6782032096 : Int)-1) * 8008655056218067627 < (49399164375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3675475714805511434 rfl
  have hInt4 : (49399164375000000 : Int) * 1099511627776 ≤ (6782032096 : Int) * 8008655056218067627 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4333179341412556192 rfl
  have hBridge5 : (rup q11EdgeS000G004082P07AtanRatio) = N3.frac (6782032096) 1099511627776 := root129_rup_cert (6782032096 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P07AtanUp = N3.frac (211938503) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6782032096 : Int) * 34359738368 = (211938503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P07AtanRatio) = q11EdgeS000G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P07AtanH0 : Rat := ((198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G004082P07AtanH1 : Rat := ((164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G004082P07AtanH2 : Rat := ((136043526822998703654641297931985644728351897275303949273262050668419838877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G004082P07AtanH3 : Rat := ((16076042287769466586801913637005396927212741291911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G004082P07AtanH4 : Rat := ((13297770052126882430966711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P07AtanP1 : Rat := ((45995959337610089025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P07AtanP2 : Rat := ((2115628275387080739541072161468425450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P07AtanP3 : Rat := ((97310352128202325222860378766267286898808315487081991890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P07AtanP4 : Rat := ((4475882999617313539711837076159596151663542824854779886643557504043234312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P07AtanP5 : Rat := ((205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P07AtanP6 : Rat := ((9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P07AtanH6_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 6 0 = q11EdgeS000G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P07AtanH5_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 5 1 = q11EdgeS000G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45995959337610089025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH6)) = q11EdgeS000G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 5 0 q11EdgeS000G004082P07AtanH6 q11EdgeS000G004082P07AtanH5 q11EdgeS000G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9b34d91055813e1 : q11EdgeS000G004082P07AtanH4 = N3.frac (13297770052126882430966711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanH4_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 4 2 = q11EdgeS000G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH4 = N3.frac (13297770052126882430966711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9b34d91055813e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45995959337610089025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-45995959337610089025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH5) = N3.frac (-45995959337610089025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-45995959337610089025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297770052126882430966711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH5)) = N3.frac (13297770052126882430966711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297770052126882430966711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297770052126882430966711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH5)) = q11EdgeS000G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 4 1 q11EdgeS000G004082P07AtanH5 q11EdgeS000G004082P07AtanH4 q11EdgeS000G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_58bb90c309109683 : q11EdgeS000G004082P07AtanH3 = N3.frac (16076042287769466586801913637005396927212741291911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanH3_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 3 3 = q11EdgeS000G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH3 = N3.frac (16076042287769466586801913637005396927212741291911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58bb90c309109683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH4 = N3.frac (13297770052126882430966711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9b34d91055813e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45995959337610089025 : Int) * (13297770052126882430966711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-67960410066501919802788981959469857502382975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH4) = N3.frac (-67960410066501919802788981959469857502382975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-67960410066501919802788981959469857502382975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076042287769466586801913637005396927212741291911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH4)) = N3.frac (16076042287769466586801913637005396927212741291911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076042287769466586801913637005396927212741291911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076042287769466586801913637005396927212741291911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH4)) = q11EdgeS000G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 3 2 q11EdgeS000G004082P07AtanH4 q11EdgeS000G004082P07AtanH3 q11EdgeS000G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_741f3cde1e6dc24c : q11EdgeS000G004082P07AtanH2 = N3.frac (136043526822998703654641297931985644728351897275303949273262050668419838877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanH2_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 2 4 = q11EdgeS000G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH2 = N3.frac (136043526822998703654641297931985644728351897275303949273262050668419838877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741f3cde1e6dc24c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH3 = N3.frac (16076042287769466586801913637005396927212741291911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58bb90c309109683
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-45995959337610089025 : Int) * (16076042287769466586801913637005396927212741291911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-739432987377944654521925043816198072872556823742100420325366222376775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH3) = N3.frac (-739432987377944654521925043816198072872556823742100420325366222376775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-739432987377944654521925043816198072872556823742100420325366222376775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043526822998703654641297931985644728351897275303949273262050668419838877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH3)) = N3.frac (136043526822998703654641297931985644728351897275303949273262050668419838877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043526822998703654641297931985644728351897275303949273262050668419838877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043526822998703654641297931985644728351897275303949273262050668419838877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH3)) = q11EdgeS000G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 2 3 q11EdgeS000G004082P07AtanH3 q11EdgeS000G004082P07AtanH2 q11EdgeS000G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa0ef83c639ff53d : q11EdgeS000G004082P07AtanH1 = N3.frac (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanH1_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 1 5 = q11EdgeS000G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH1 = N3.frac (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa0ef83c639ff53d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH2 = N3.frac (136043526822998703654641297931985644728351897275303949273262050668419838877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_741f3cde1e6dc24c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-45995959337610089025 : Int) * (136043526822998703654641297931985644728351897275303949273262050668419838877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-1251490505579143166467919811537887590554612383281599628790812465376129296418476120468025204985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH2) = N3.frac (-1251490505579143166467919811537887590554612383281599628790812465376129296418476120468025204985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-1251490505579143166467919811537887590554612383281599628790812465376129296418476120468025204985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH2)) = N3.frac (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH2)) = q11EdgeS000G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 1 4 q11EdgeS000G004082P07AtanH2 q11EdgeS000G004082P07AtanH1 q11EdgeS000G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_287b6f75fdc8a657 : q11EdgeS000G004082P07AtanH0 = N3.frac (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanH0_exact : hsum (-q11EdgeS000G004082P07AtanDown ^ 2) 0 6 = q11EdgeS000G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge8 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (-45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P07AtanH0 = N3.frac (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_287b6f75fdc8a657
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P07AtanH1 = N3.frac (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa0ef83c639ff53d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-45995959337610089025 : Int) * (164467247294393338914917267615620899161636584384312418487035831364914790497220066923406676618501397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-2521609606307192982453488221357447419200430651617183120868394183270919192559164497830653482366211615768788534418955975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH1) = N3.frac (-2521609606307192982453488221357447419200430651617183120868394183270919192559164497830653482366211615768788534418955975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-2521609606307192982453488221357447419200430651617183120868394183270919192559164497830653482366211615768788534418955975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH1)) = N3.frac (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P07AtanDown ^ 2)) * q11EdgeS000G004082P07AtanH1)) = q11EdgeS000G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P07AtanDown ^ 2) 0 5 q11EdgeS000G004082P07AtanH1 q11EdgeS000G004082P07AtanH0 q11EdgeS000G004082P07AtanH1_exact hBridge33
theorem q11EdgeS000G004082P07AtanP0_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c85e868344e33c2 : q11EdgeS000G004082P07AtanP1 = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP1_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP1 = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c85e868344e33c2
  have hBridge2 : q11EdgeS000G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP0 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45995959337610089025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (45995959337610089025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP0 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 0 q11EdgeS000G004082P07AtanP0 q11EdgeS000G004082P07AtanP1 q11EdgeS000G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5efa59aa6a77ed3e : q11EdgeS000G004082P07AtanP2 = N3.frac (2115628275387080739541072161468425450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP2_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP2 = N3.frac (2115628275387080739541072161468425450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5efa59aa6a77ed3e
  have hBridge2 : q11EdgeS000G004082P07AtanP1 = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c85e868344e33c2
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45995959337610089025 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2115628275387080739541072161468425450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP1 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (2115628275387080739541072161468425450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2115628275387080739541072161468425450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2115628275387080739541072161468425450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP1 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 1 q11EdgeS000G004082P07AtanP1 q11EdgeS000G004082P07AtanP2 q11EdgeS000G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b68849edf6f03679 : q11EdgeS000G004082P07AtanP3 = N3.frac (97310352128202325222860378766267286898808315487081991890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP3_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP3 = N3.frac (97310352128202325222860378766267286898808315487081991890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b68849edf6f03679
  have hBridge2 : q11EdgeS000G004082P07AtanP2 = N3.frac (2115628275387080739541072161468425450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5efa59aa6a77ed3e
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2115628275387080739541072161468425450625 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (97310352128202325222860378766267286898808315487081991890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP2 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (97310352128202325222860378766267286898808315487081991890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97310352128202325222860378766267286898808315487081991890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (97310352128202325222860378766267286898808315487081991890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP2 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 2 q11EdgeS000G004082P07AtanP2 q11EdgeS000G004082P07AtanP3 q11EdgeS000G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_44f30f6ea231c046 : q11EdgeS000G004082P07AtanP4 = N3.frac (4475882999617313539711837076159596151663542824854779886643557504043234312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP4_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP4 = N3.frac (4475882999617313539711837076159596151663542824854779886643557504043234312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44f30f6ea231c046
  have hBridge2 : q11EdgeS000G004082P07AtanP3 = N3.frac (97310352128202325222860378766267286898808315487081991890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b68849edf6f03679
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97310352128202325222860378766267286898808315487081991890625 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4475882999617313539711837076159596151663542824854779886643557504043234312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP3 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (4475882999617313539711837076159596151663542824854779886643557504043234312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4475882999617313539711837076159596151663542824854779886643557504043234312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4475882999617313539711837076159596151663542824854779886643557504043234312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP3 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 3 q11EdgeS000G004082P07AtanP3 q11EdgeS000G004082P07AtanP4 q11EdgeS000G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c1a9eba5c80c346 : q11EdgeS000G004082P07AtanP5 = N3.frac (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP5_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP5 = N3.frac (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c1a9eba5c80c346
  have hBridge2 : q11EdgeS000G004082P07AtanP4 = N3.frac (4475882999617313539711837076159596151663542824854779886643557504043234312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44f30f6ea231c046
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4475882999617313539711837076159596151663542824854779886643557504043234312890625 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP4 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP4 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 4 q11EdgeS000G004082P07AtanP4 q11EdgeS000G004082P07AtanP5 q11EdgeS000G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66268f5ca1b02cb7 : q11EdgeS000G004082P07AtanP6 = N3.frac (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanP6_exact : (q11EdgeS000G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P07AtanP6 = N3.frac (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66268f5ca1b02cb7
  have hBridge2 : q11EdgeS000G004082P07AtanP5 = N3.frac (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c1a9eba5c80c346
  have hBridge3 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6782032095 : Int) * (6782032095 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (45995959337610089025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P07AtanDown ^ 2) = (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanDown) := pow_two q11EdgeS000G004082P07AtanDown
  have hBridge10 : (q11EdgeS000G004082P07AtanDown ^ 2) = N3.frac (45995959337610089025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205872532450298227229015795043167850177011059437940731566203938796625797065853492808313611337890625 : Int) * (45995959337610089025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P07AtanP5 * (q11EdgeS000G004082P07AtanDown ^ 2)) = N3.frac (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P07AtanP5 * (q11EdgeS000G004082P07AtanDown ^ 2)) = q11EdgeS000G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P07AtanDown ^ 2) 5 q11EdgeS000G004082P07AtanP5 q11EdgeS000G004082P07AtanP6 q11EdgeS000G004082P07AtanP5_exact hBridge19
def q11EdgeS000G004082P07AtanSeries : QI := ⟨((21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Rat) / (1001 * 2 ^ 520)), ((21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G004082P07AtanShifted : QI := ⟨((21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Rat) / (1001 * 2 ^ 520)), ((21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G004082P07AtanPositive : QI := ⟨((512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G004082P07AtanValue : QI := ⟨((430081720023 : Rat) / 274877906944), ((860163440047 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_06dec7cc25a2fc7d : q11EdgeS000G004082P07AtanSeries.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0da9715875c2190a : q11EdgeS000G004082P07AtanSeries.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanSeries_exact : atser q11EdgeS000G004082P07AtanRatio = q11EdgeS000G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P07AtanRatio q11EdgeS000G004082P07AtanDown q11EdgeS000G004082P07AtanUp q11EdgeS000G004082P07AtanH0 q11EdgeS000G004082P07AtanP6 q11EdgeS000G004082P07AtanSeries
    q11EdgeS000G004082P07AtanDown_exact q11EdgeS000G004082P07AtanUp_exact q11EdgeS000G004082P07AtanH0_exact q11EdgeS000G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07AtanDown = N3.frac (6782032095) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P07AtanUp = N3.frac (211938503) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G004082P07AtanH0 = N3.frac (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_287b6f75fdc8a657
  have hBridge7 : q11EdgeS000G004082P07AtanP6 = N3.frac (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_66268f5ca1b02cb7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6782032095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6782032095 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (6782032095 : Int) * (198830719003085654210523322756010556875968145617198593304839902059446595976104212821984861549088246808948775453367138033977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (1348476317750853310889841061677307450891638897773474443782276334603823411848436624423411852630047907845571928335684105964727214491815 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) = N3.frac (1348476317750853310889841061677307450891638897773474443782276334603823411848436624423411852630047907845571928335684105964727214491815) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6782032095 : Int) * (9469304631314730805745880001745653294514995048732650718801859001267848958617804272232369220861507917888878261962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) = N3.frac (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat)) = N3.frac (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1348476317750853310889841061677307450891638897773474443782276334603823411848436624423411852630047907845571928335684105964727214491815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) - ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat))) = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1348476317750853310889841061677307450891638897773474443782276334603823411848436624423411852630047907845571928335684105964727214491815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (64221127926908646370853768585857676670143183879270926249339027692263197328958275412708045353772890249218997016180141917724609375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (21192701889682277020383106986038308816776026772751355464550048832998396888273002330366724855100898471472930304696233451850433921673556962473415679877960264595 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) + ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat))) = N3.frac (21192701889682277020383106986038308816776026772751355464550048832998396888273002330366724855100898471472930304696233451850433921673556962473415679877960264595) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((211938503 : Int) * 1099511627776 - (6782032095 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P07AtanUp - q11EdgeS000G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((21192701889682277020383106986038308816776026772751355464550048832998396888273002330366724855100898471472930304696233451850433921673556962473415679877960264595 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) + ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P07AtanUp - q11EdgeS000G004082P07AtanDown)) = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P07AtanSeries.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06dec7cc25a2fc7d
  have hBridge52 : q11EdgeS000G004082P07AtanSeries.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da9715875c2190a
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) - ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat))) = q11EdgeS000G004082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanH0) + ((q11EdgeS000G004082P07AtanDown * q11EdgeS000G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P07AtanUp - q11EdgeS000G004082P07AtanDown)) = q11EdgeS000G004082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f25f65943293243d : q11EdgeS000G004082P07AtanShifted.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41713e675f2ac55f : q11EdgeS000G004082P07AtanShifted.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanShifted_exact : atanS q11EdgeS000G004082P07AtanReduced = q11EdgeS000G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P07AtanReduced q11EdgeS000G004082P07AtanRatio q11EdgeS000G004082P07AtanIndex q11EdgeS000G004082P07AtanSeries q11EdgeS000G004082P07AtanShifted
    q11EdgeS000G004082P07AtanIndex_exact q11EdgeS000G004082P07AtanRatio_exact q11EdgeS000G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07AtanSeries.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06dec7cc25a2fc7d
  have hBridge5 : q11EdgeS000G004082P07AtanSeries.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da9715875c2190a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P07AtanSeries.lo) = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P07AtanSeries.hi) = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P07AtanShifted.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f25f65943293243d
  have hBridge17 : q11EdgeS000G004082P07AtanShifted.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41713e675f2ac55f
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P07AtanSeries.lo) = q11EdgeS000G004082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P07AtanSeries.hi) = q11EdgeS000G004082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_de802a8c28def1c7 : q11EdgeS000G004082P07AtanPositive.lo = N3.frac (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7a2358a2b98de9d : q11EdgeS000G004082P07AtanPositive.hi = N3.frac (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P07AtanPositive_exact : atanP q11EdgeS000G004082P07AtanMagnitude = q11EdgeS000G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P07AtanMagnitude q11EdgeS000G004082P07AtanReduced q11EdgeS000G004082P07AtanShifted q11EdgeS000G004082P07AtanPositive
    q11EdgeS000G004082P07AtanReduced_exact q11EdgeS000G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07AtanMagnitude = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49399164375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49399164374999999 rfl
  have hInt7 : (1 : Int) * 49399164375000000 < (8008655056218067627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7959255891843067626 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P07AtanShifted.lo = N3.frac (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f25f65943293243d
  have hBridge24 : q11EdgeS000G004082P07AtanShifted.hi = N3.frac (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41713e675f2ac55f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (21192701892807147319249415209651287643798986244805702205357684955008413004857999440925310240841324880639485767827220209902961951191900386128383253469556730771 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P07AtanShifted.hi) = N3.frac (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (21192701889682277020383106976148255116032095231639875102327966625796346570865279687968514590492366082813355891139194467369408823293831421981673824548370420845 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P07AtanShifted.lo) = N3.frac (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P07AtanPositive.lo = N3.frac (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de802a8c28def1c7
  have hBridge46 : q11EdgeS000G004082P07AtanPositive.hi = N3.frac (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a2358a2b98de9d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P07AtanShifted.hi) = q11EdgeS000G004082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P07AtanShifted.lo) = q11EdgeS000G004082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P07AtanValue_exact : atanI q11EdgeS000G004082P07AtanArgument = q11EdgeS000G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P07AtanArgument q11EdgeS000G004082P07AtanMagnitude q11EdgeS000G004082P07AtanPositive q11EdgeS000G004082P07AtanValue
    q11EdgeS000G004082P07AtanMagnitude_exact q11EdgeS000G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07AtanArgument = N3.frac (8008655056218067627) (49399164375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49399164375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49399164374999999 rfl
  have hInt7 : (0 : Int) * 49399164375000000 ≤ (8008655056218067627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8008655056218067627 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P07AtanPositive.lo = N3.frac (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de802a8c28def1c7
  have hBridge10 : q11EdgeS000G004082P07AtanPositive.hi = N3.frac (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a2358a2b98de9d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720326880092 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 252113244319464185636789767762624370125258433529100276448820868302003565794728633493942885720518748720493638595954176094815314057957690044736017819013380088901416527748661248 rfl
  have hInt13 : (512676083750079724331044370513262372715762276208662629920951624100484389125919696439140270956496580283050875209009431529145498933782375970120356245372245330423341182985406173 : Int) * 1099511627776 < ((1720326880092 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75553155530939615551530520889818305011627435279810508978456597644419427225379289449872450521304257410310118485214587013207333322285437799902167792683157511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P07AtanPositive.lo) = N3.frac (1720326880092) 1099511627776 := root129_rdn_cert (1720326880092 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720326880094 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 252113246120829270008932894371090864567976733050265209866817999558158114816042973437022274793372829463490108817900046068338989299957150542763935414492389567319828135344603135 rfl
  have hInt17 : (512676083750377735187295654576408952776674322427808119959751527986117923387718780583691416268500821565348280011087994815580076603608430525191672697769637337399179510946232611 : Int) * 1099511627776 ≤ (1720326880094 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75553153729574531179387394281351810568909135758645575560459466388264878204064949506793061448450176667313648263268717039683658080285977301874250197204148032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G004082P07AtanPositive.hi) = N3.frac (1720326880094) 1099511627776 := root129_rup_cert (1720326880094 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P07AtanValue.lo = N3.frac (430081720023) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G004082P07AtanValue.hi = N3.frac (860163440047) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720326880092 : Int) * 274877906944 = (430081720023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P07AtanPositive.lo) = q11EdgeS000G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720326880094 : Int) * 549755813888 = (860163440047 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P07AtanPositive.hi) = q11EdgeS000G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P07 : EV := ⟨⟨((-130744225313 : Rat) / 137438953472), ((-1045953802501 : Rat) / 1099511627776)⟩, ⟨((545244486217 : Rat) / 2199023255552), ((545244486219 : Rat) / 2199023255552)⟩, ⟨((430081720023 : Rat) / 274877906944), ((860163440047 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G004082P07AtU_exact : edge q11EdgeS000G004082P07U q11EdgeS000G004082Y = q11EdgeS000G004082P07 := by
  refine q11Edge082_exact q11EdgeS000G004082P07U q11EdgeS000G004082Y q11EdgeS000G004082P07LogArgument q11EdgeS000G004082P07AtanArgument q11EdgeS000G004082P07LogValue q11EdgeS000G004082P07AtanValue q11EdgeS000G004082P07
    q11EdgeS000G004082P07LogArgument_exact q11EdgeS000G004082P07AtanArgument_exact q11EdgeS000G004082P07LogValue_exact q11EdgeS000G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P07U = N3.frac (8008655056218067627) (6250074454032255625) := rfl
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
  have hInt17 : 0 < (6250074454032255625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250074454032255624 rfl
  have hInt18 : (0 : Int) * 6250074454032255625 ≤ (8008655056218067627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8008655056218067627 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P07LogValue.lo = N3.frac (545244486217) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082P07LogValue.hi = N3.frac (545244486219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545244486217 : Int) * (2199023255552 : Int) = (545244486217 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) = N3.frac (545244486217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545244486219 : Int) * (2199023255552 : Int) = (545244486219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) = N3.frac (545244486219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P07AtanValue.lo = N3.frac (430081720023) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G004082P07AtanValue.hi = N3.frac (860163440047) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545244486217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653778769335 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653778769335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748811814669679947621072896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8008655056218067627 : Int) * (-1653778769335 : Int) * (2748811814669679947621072896000 : Int) = (-2648908740580168223914372763609 : Int) * 6250074454032255625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2648908740580168223914372763609) (2748811814669679947621072896000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (430081720023 : Int) * (42950184604213749181579264 : Int) = (531141939552472644515625 : Int) * 10000119126451609 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.lo) = N3.frac (531141939552472644515625) (42950184604213749181579264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748811814669679947621072896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (42950184604213749181579264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748811814669679947621072896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2648908740580168223914372763609 : Int) * 42950184604213749181579264 + (531141939552472644515625 : Int) * 2748811814669679947621072896000) * (2748811814669679947621072896000 : Int) = (-2614915656448809974665372763609 : Int) * 2748811814669679947621072896000 * 42950184604213749181579264 := rfl
  have hBridge57 : ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.lo)) = N3.frac (-2614915656448809974665372763609) (2748811814669679947621072896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545244486219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653778769333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653778769333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6250074454032255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8008655056218067627 : Int) * (-1653778769333 : Int) * (13744059073348399738105364480000 : Int) = (-13244543702884823809459427682791 : Int) * 6250074454032255625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13244543702884823809459427682791) (13744059073348399738105364480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (860163440047 : Int) * (85900369208427498363158528 : Int) = (1062283879106180268140625 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.hi) = N3.frac (1062283879106180268140625) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13744059073348399738105364480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13244543702884823809459427682791 : Int) * 85900369208427498363158528 + (1062283879106180268140625 : Int) * 13744059073348399738105364480000) * (13744059073348399738105364480000 : Int) = (-13074578282227834966556927682791 : Int) * 13744059073348399738105364480000 * 85900369208427498363158528 := rfl
  have hBridge77 : ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.hi)) = N3.frac (-13074578282227834966556927682791) (13744059073348399738105364480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748811814669679947621072896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1045953802504 : Int) * 2748811814669679947621072896000 ≤ (-2614915656448809974665372763609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693623068511416273824085180416 rfl
  have hInt80 : (-2614915656448809974665372763609 : Int) * 1099511627776 < ((-1045953802504 : Int)+1) * 2748811814669679947621072896000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55188746158263673796987715583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.lo))) = N3.frac (-1045953802504) 1099511627776 := root129_rdn_cert (-1045953802504 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13744059073348399738105364480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1045953802501 : Int)-1) * 13744059073348399738105364480000 < (-13074578282227834966556927682791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3808475732708844305597736157183 rfl
  have hInt84 : (-13074578282227834966556927682791 : Int) * 1099511627776 ≤ (-1045953802501 : Int) * 13744059073348399738105364480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9935583340639555432507628322816 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.hi))) = N3.frac (-1045953802501) 1099511627776 := root129_rup_cert (-1045953802501 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P07.g.lo = N3.frac (-130744225313) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1045953802504 : Int) * 137438953472 = (-130744225313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.lo))) = q11EdgeS000G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P07.g.hi = N3.frac (-1045953802501) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1045953802501 : Int) * 1099511627776 = (-1045953802501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P07AtanValue.hi))) = q11EdgeS000G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P07.l.lo = N3.frac (545244486217) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545244486217 : Int) * 2199023255552 = (545244486217 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.lo) = q11EdgeS000G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P07.l.hi = N3.frac (545244486219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545244486219 : Int) * 2199023255552 = (545244486219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P07LogValue.hi) = q11EdgeS000G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P07.a.lo = N3.frac (430081720023) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430081720023 : Int) * 274877906944 = (430081720023 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G004082P07AtanValue.lo = q11EdgeS000G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P07.a.hi = N3.frac (860163440047) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860163440047 : Int) * 549755813888 = (860163440047 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G004082P07AtanValue.hi = q11EdgeS000G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P07_exact : edge (q11EdgeS000G004082X - pinnedEdge 7) q11EdgeS000G004082Y = q11EdgeS000G004082P07 := by
  rw [q11EdgeS000G004082P07U_exact]
  exact q11EdgeS000G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
