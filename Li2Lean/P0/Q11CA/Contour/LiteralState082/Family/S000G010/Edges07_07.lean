/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082P07U : Rat := ((800823306549661135787 : Rat) / 625040537523791455625)
def q11EdgeS000G010082P07LogArgument : Rat := ((641450832580954264960361930338654852109369 : Rat) / 390675673548030154674080830235756344140625)
def q11EdgeS000G010082P07AtanArgument : Rat := ((800823306549661135787 : Rat) / 11526676356250000000)
theorem q11EdgeS000G010082P07U_exact : q11EdgeS000G010082X - pinnedEdge 7 = q11EdgeS000G010082P07U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (36 : Int) * 5000324300190331645000) * (625040537523791455625 : Int) = (800823306549661135787 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 7) = N3.frac (800823306549661135787) (625040537523791455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P07U = N3.frac (800823306549661135787) (625040537523791455625) := rfl
  have hInt9 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800823306549661135787 : Int) * 625040537523791455625 = (800823306549661135787 : Int) * 625040537523791455625 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 7) = q11EdgeS000G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P07LogArgument_exact : q11EdgeS000G010082P07U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P07LogArgument := by
  have hBridge1 : q11EdgeS000G010082P07U = N3.frac (800823306549661135787) (625040537523791455625) := rfl
  have hInt2 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800823306549661135787 : Int) * (800823306549661135787 : Int) * (390675673548030154674080830235756344140625 : Int) = (641317968313132532183447867838654852109369 : Int) * 625040537523791455625 * 625040537523791455625 := rfl
  have hBridge6 : (q11EdgeS000G010082P07U * q11EdgeS000G010082P07U) = N3.frac (641317968313132532183447867838654852109369) (390675673548030154674080830235756344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07U ^ 2) = (q11EdgeS000G010082P07U * q11EdgeS000G010082P07U) := pow_two q11EdgeS000G010082P07U
  have hBridge8 : (q11EdgeS000G010082P07U ^ 2) = N3.frac (641317968313132532183447867838654852109369) (390675673548030154674080830235756344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641317968313132532183447867838654852109369 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 390675673548030154674080830235756344140625) * (390675673548030154674080830235756344140625 : Int) = (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P07U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P07LogArgument = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := rfl
  have hInt23 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 = (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 := rfl
  have hBridge26 : ((q11EdgeS000G010082P07U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P07AtanArgument_exact : q11EdgeS000G010082P07U / q11EdgeS000G010082Y = q11EdgeS000G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P07U = N3.frac (800823306549661135787) (625040537523791455625) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800823306549661135787 : Int) * 1000064860038066329 * (11526676356250000000 : Int) = (800823306549661135787 : Int) * 625040537523791455625 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P07U / q11EdgeS000G010082Y) = N3.frac (800823306549661135787) (11526676356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P07AtanArgument = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hInt10 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800823306549661135787 : Int) * 11526676356250000000 = (800823306549661135787 : Int) * 11526676356250000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P07U / q11EdgeS000G010082Y) = q11EdgeS000G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P07LogK : Int := 1
def q11EdgeS000G010082P07LogDown : Rat := ((14103823373 : Rat) / 17179869184)
def q11EdgeS000G010082P07LogUp : Rat := ((902644695873 : Rat) / 1099511627776)
def q11EdgeS000G010082P07LogY : Rat := ((-3076045811 : Rat) / 31283692557)
theorem q11EdgeS000G010082P07LogK_exact : logRed q11EdgeS000G010082P07LogArgument = q11EdgeS000G010082P07LogK := by
  have hBridge1 : q11EdgeS000G010082P07LogArgument = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := rfl
  have hInt2 : (390675673548030154674080830235756344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-141297171521118490562106149561921663372396 : Int) * 641450832580954264960361930338654852109369 + (231995986569695009804515725884626860604925 : Int) * 390675673548030154674080830235756344140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P07LogArgument.num = (641450832580954264960361930338654852109369 : Int) ∧ q11EdgeS000G010082P07LogArgument.den = (390675673548030154674080830235756344140625 : Nat) := N3.canonical hInt2 (-141297171521118490562106149561921663372396) (231995986569695009804515725884626860604925) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641450832580954264960361930338654852109369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641450832580954264960361930338654852109369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641450832580954264960361930338654852109369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390675673548030154674080830235756344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390675673548030154674080830235756344140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390675673548030154674080830235756344140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641450832580954264960361930338654852109369 : Int) * 1 * (390675673548030154674080830235756344140625 : Int) = (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P07LogArgument / pow2z (0 : Int)) = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390675673548030154674080830235756344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390675673548030154674080830235756344140624 rfl
  have hInt41 : (4 : Int) * 390675673548030154674080830235756344140625 < (641450832580954264960361930338654852109369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361649803550742176184762470072939179765606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641450832580954264960361930338654852109369 : Int) - (Nat.log2 390675673548030154674080830235756344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G010082P07LogDown_exact : rdn (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK) = q11EdgeS000G010082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogArgument = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := rfl
  have hInt10 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781351347096060309348161660471512688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641450832580954264960361930338654852109369 : Int) * 1 * (781351347096060309348161660471512688281250 : Int) = (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK) = N3.frac (641450832580954264960361930338654852109369) (781351347096060309348161660471512688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781351347096060309348161660471512688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902644695872 : Int) * 781351347096060309348161660471512688281250 ≤ (641450832580954264960361930338654852109369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654610861035525566156820743594811720233344 rfl
  have hInt18 : (641450832580954264960361930338654852109369 : Int) * 1099511627776 < ((902644695872 : Int)+1) * 781351347096060309348161660471512688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126740486060534743191340916876700968047905 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK)) = N3.frac (902644695872) 1099511627776 := root129_rdn_cert (902644695872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P07LogDown = N3.frac (14103823373) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902644695872 : Int) * 17179869184 = (14103823373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK)) = q11EdgeS000G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P07LogUp_exact : rup (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK) = q11EdgeS000G010082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogArgument = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := rfl
  have hInt10 : (390675673548030154674080830235756344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781351347096060309348161660471512688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641450832580954264960361930338654852109369 : Int) * 1 * (781351347096060309348161660471512688281250 : Int) = (641450832580954264960361930338654852109369 : Int) * 390675673548030154674080830235756344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK) = N3.frac (641450832580954264960361930338654852109369) (781351347096060309348161660471512688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781351347096060309348161660471512688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902644695873 : Int)-1) * 781351347096060309348161660471512688281250 < (641450832580954264960361930338654852109369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654610861035525566156820743594811720233343 rfl
  have hInt18 : (641450832580954264960361930338654852109369 : Int) * 1099511627776 ≤ (902644695873 : Int) * 781351347096060309348161660471512688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126740486060534743191340916876700968047906 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK)) = N3.frac (902644695873) 1099511627776 := root129_rup_cert (902644695873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P07LogUp = N3.frac (902644695873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902644695873 : Int) * 1099511627776 = (902644695873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P07LogArgument / pow2z q11EdgeS000G010082P07LogK)) = q11EdgeS000G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P07LogY_exact : logCoordinate q11EdgeS000G010082P07LogDown = q11EdgeS000G010082P07LogY := by
  have hBridge1 : q11EdgeS000G010082P07LogDown = N3.frac (14103823373) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((14103823373 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3076045811 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P07LogDown - (1 : Rat)) = N3.frac (-3076045811) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((14103823373 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (31283692557 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P07LogDown + (1 : Rat)) = N3.frac (31283692557) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3076045811 : Int) * 17179869184 * (31283692557 : Int) = (-3076045811 : Int) * 17179869184 * (31283692557 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P07LogDown - (1 : Rat)) / (q11EdgeS000G010082P07LogDown + (1 : Rat))) = N3.frac (-3076045811) (31283692557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P07LogDown = ((q11EdgeS000G010082P07LogDown - (1 : Rat)) / (q11EdgeS000G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P07LogDown = N3.frac (-3076045811) (31283692557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt23 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3076045811 : Int) * 31283692557 = (-3076045811 : Int) * 31283692557 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P07LogDown = q11EdgeS000G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P07LogH0 : Rat := ((115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076 : Rat) / 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955)
def q11EdgeS000G010082P07LogH1 : Rat := ((39472240066763950064677442760135609940748663037064614953707129419102031766066037873401 : Rat) / 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795)
def q11EdgeS000G010082P07LogH2 : Rat := ((24226406217968186514254673064196707360894250830946262718288675616 : Rat) / 120294987075555956820596596719363679515963407456817611775122471955)
def q11EdgeS000G010082P07LogH3 : Rat := ((3538528422474136802978390090261130347672845 : Rat) / 24583375063552241371818678067200582222427359)
def q11EdgeS000G010082P07LogH4 : Rat := ((401871190388600185564 : Rat) / 3588454540003289726913)
def q11EdgeS000G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P07LogP1 : Rat := ((9462057831370647721 : Rat) / 978669420000897198249)
def q11EdgeS000G010082P07LogP2 : Rat := ((89530538404202604903198086035082493841 : Rat) / 957793833644892520979948496124698008666001)
def q11EdgeS000G010082P07LogP3 : Rat := ((847143132054315791054325119242097847779708571260163186361 : Rat) / 937363535653682780420233221189846853371143434728448922923032249)
def q11EdgeS000G010082P07LogP4 : Rat := ((8015717306946397519349270937113298518092374264128602507826758026103802933281 : Rat) / 917369027768180048500721936107593614607785150295921714533474885934258060495573332001)
def q11EdgeS000G010082P07LogP5 : Rat := ((75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601 : Rat) / 897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249)
def q11EdgeS000G010082P07LogP6 : Rat := ((717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321 : Rat) / 878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001)
theorem q11EdgeS000G010082P07LogH6_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 6 0 = q11EdgeS000G010082P07LogH6 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P07LogH5_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 5 1 = q11EdgeS000G010082P07LogH5 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 978669420000897198249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH6)) = q11EdgeS000G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 5 0 q11EdgeS000G010082P07LogH6 q11EdgeS000G010082P07LogH5 q11EdgeS000G010082P07LogH6_exact hBridge32
theorem q11EdgeS000G010082P07LogH4_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 4 2 = q11EdgeS000G010082P07LogH4 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH4 = N3.frac (401871190388600185564) (3588454540003289726913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10765363620009869180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (1 : Int) * (10765363620009869180739 : Int) = (9462057831370647721 : Int) * 978669420000897198249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH5) = N3.frac (9462057831370647721) (10765363620009869180739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10765363620009869180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3588454540003289726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10765363620009869180739 + (9462057831370647721 : Int) * 9) * (3588454540003289726913 : Int) = (401871190388600185564 : Int) * 9 * 10765363620009869180739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH5)) = N3.frac (401871190388600185564) (3588454540003289726913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3588454540003289726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3588454540003289726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (401871190388600185564 : Int) * 3588454540003289726913 = (401871190388600185564 : Int) * 3588454540003289726913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH5)) = q11EdgeS000G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 4 1 q11EdgeS000G010082P07LogH5 q11EdgeS000G010082P07LogH4 q11EdgeS000G010082P07LogH5_exact hBridge32
theorem q11EdgeS000G010082P07LogH3_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 3 3 = q11EdgeS000G010082P07LogH3 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH3 = N3.frac (3538528422474136802978390090261130347672845) (24583375063552241371818678067200582222427359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH4 = N3.frac (401871190388600185564) (3588454540003289726913) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3588454540003289726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3511910723364605910259811152457226031775337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (401871190388600185564 : Int) * (3511910723364605910259811152457226031775337 : Int) = (3802528444218698959796991114843473699644 : Int) * 978669420000897198249 * 3588454540003289726913 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH4) = N3.frac (3802528444218698959796991114843473699644) (3511910723364605910259811152457226031775337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3511910723364605910259811152457226031775337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24583375063552241371818678067200582222427359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3511910723364605910259811152457226031775337 + (3802528444218698959796991114843473699644 : Int) * 7) * (24583375063552241371818678067200582222427359 : Int) = (3538528422474136802978390090261130347672845 : Int) * 7 * 3511910723364605910259811152457226031775337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH4)) = N3.frac (3538528422474136802978390090261130347672845) (24583375063552241371818678067200582222427359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24583375063552241371818678067200582222427359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24583375063552241371818678067200582222427359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3538528422474136802978390090261130347672845 : Int) * 24583375063552241371818678067200582222427359 = (3538528422474136802978390090261130347672845 : Int) * 24583375063552241371818678067200582222427359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH4)) = q11EdgeS000G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 3 2 q11EdgeS000G010082P07LogH4 q11EdgeS000G010082P07LogH3 q11EdgeS000G010082P07LogH4_exact hBridge32
theorem q11EdgeS000G010082P07LogH2_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 2 4 = q11EdgeS000G010082P07LogH2 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH2 = N3.frac (24226406217968186514254673064196707360894250830946262718288675616) (120294987075555956820596596719363679515963407456817611775122471955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH3 = N3.frac (3538528422474136802978390090261130347672845) (24583375063552241371818678067200582222427359) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24583375063552241371818678067200582222427359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24058997415111191364119319343872735903192681491363522355024494391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (3538528422474136802978390090261130347672845 : Int) * (24058997415111191364119319343872735903192681491363522355024494391 : Int) = (33481760571399030027070744064794291540313867916548072652836245 : Int) * 978669420000897198249 * 24583375063552241371818678067200582222427359 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH3) = N3.frac (33481760571399030027070744064794291540313867916548072652836245) (24058997415111191364119319343872735903192681491363522355024494391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24058997415111191364119319343872735903192681491363522355024494391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120294987075555956820596596719363679515963407456817611775122471955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24058997415111191364119319343872735903192681491363522355024494391 + (33481760571399030027070744064794291540313867916548072652836245 : Int) * 5) * (120294987075555956820596596719363679515963407456817611775122471955 : Int) = (24226406217968186514254673064196707360894250830946262718288675616 : Int) * 5 * 24058997415111191364119319343872735903192681491363522355024494391 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH3)) = N3.frac (24226406217968186514254673064196707360894250830946262718288675616) (120294987075555956820596596719363679515963407456817611775122471955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120294987075555956820596596719363679515963407456817611775122471955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120294987075555956820596596719363679515963407456817611775122471955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24226406217968186514254673064196707360894250830946262718288675616 : Int) * 120294987075555956820596596719363679515963407456817611775122471955 = (24226406217968186514254673064196707360894250830946262718288675616 : Int) * 120294987075555956820596596719363679515963407456817611775122471955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH3)) = q11EdgeS000G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 2 3 q11EdgeS000G010082P07LogH3 q11EdgeS000G010082P07LogH2 q11EdgeS000G010082P07LogH3_exact hBridge32
theorem q11EdgeS000G010082P07LogH1_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 1 5 = q11EdgeS000G010082P07LogH1 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH1 = N3.frac (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401) (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH2 = N3.frac (24226406217968186514254673064196707360894250830946262718288675616) (120294987075555956820596596719363679515963407456817611775122471955) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120294987075555956820596596719363679515963407456817611775122471955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (24226406217968186514254673064196707360894250830946262718288675616 : Int) * (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) = (229231656680692434368782159977438649193409385516852720886259298580992511533178671136 : Int) * 978669420000897198249 * 120294987075555956820596596719363679515963407456817611775122471955 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH2) = N3.frac (229231656680692434368782159977438649193409385516852720886259298580992511533178671136) (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 + (229231656680692434368782159977438649193409385516852720886259298580992511533178671136 : Int) * 3) * (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) = (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401 : Int) * 3 * 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH2)) = N3.frac (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401) (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401 : Int) * 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 = (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401 : Int) * 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH2)) = q11EdgeS000G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 1 4 q11EdgeS000G010082P07LogH2 q11EdgeS000G010082P07LogH1 q11EdgeS000G010082P07LogH2_exact hBridge32
theorem q11EdgeS000G010082P07LogH0_exact : hsum (q11EdgeS000G010082P07LogY ^ 2) 0 6 = q11EdgeS000G010082P07LogH0 := by
  have hBridge1 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt2 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge6 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge8 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P07LogH0 = N3.frac (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076) (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P07LogH1 = N3.frac (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401) (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795) := rfl
  have hInt19 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9462057831370647721 : Int) * (39472240066763950064677442760135609940748663037064614953707129419102031766066037873401 : Int) * (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) = (373488618245466092361485099694025899420974546568120920164209184462878928680758135663718500726506767169121 : Int) * 978669420000897198249 * 117729025230249772890925981800474513874665760954643286698462610361563117763598577606795 := rfl
  have hBridge23 : ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH1) = N3.frac (373488618245466092361485099694025899420974546568120920164209184462878928680758135663718500726506767169121) (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 + (373488618245466092361485099694025899420974546568120920164209184462878928680758135663718500726506767169121 : Int) * 1) * (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) = (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076 : Int) * 1 * 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH1)) = N3.frac (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076) (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076 : Int) * 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 = (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076 : Int) * 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P07LogY ^ 2) * q11EdgeS000G010082P07LogH1)) = q11EdgeS000G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 0 5 q11EdgeS000G010082P07LogH1 q11EdgeS000G010082P07LogH0 q11EdgeS000G010082P07LogH1_exact hBridge32
theorem q11EdgeS000G010082P07LogP0_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P07LogP0 := by
  have hBridge1 : q11EdgeS000G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P07LogP1_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P07LogP1 := by
  have hBridge1 : q11EdgeS000G010082P07LogP1 = N3.frac (9462057831370647721) (978669420000897198249) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9462057831370647721 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 1 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP0 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9462057831370647721 : Int) * 978669420000897198249 = (9462057831370647721 : Int) * 978669420000897198249 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP0 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 0 q11EdgeS000G010082P07LogP0 q11EdgeS000G010082P07LogP1 q11EdgeS000G010082P07LogP0_exact hBridge19
theorem q11EdgeS000G010082P07LogP2_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P07LogP2 := by
  have hBridge1 : q11EdgeS000G010082P07LogP2 = N3.frac (89530538404202604903198086035082493841) (957793833644892520979948496124698008666001) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP1 = N3.frac (9462057831370647721) (978669420000897198249) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (957793833644892520979948496124698008666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9462057831370647721 : Int) * (9462057831370647721 : Int) * (957793833644892520979948496124698008666001 : Int) = (89530538404202604903198086035082493841 : Int) * 978669420000897198249 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP1 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (89530538404202604903198086035082493841) (957793833644892520979948496124698008666001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (957793833644892520979948496124698008666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957793833644892520979948496124698008666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89530538404202604903198086035082493841 : Int) * 957793833644892520979948496124698008666001 = (89530538404202604903198086035082493841 : Int) * 957793833644892520979948496124698008666001 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP1 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 1 q11EdgeS000G010082P07LogP1 q11EdgeS000G010082P07LogP2 q11EdgeS000G010082P07LogP1_exact hBridge19
theorem q11EdgeS000G010082P07LogP3_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P07LogP3 := by
  have hBridge1 : q11EdgeS000G010082P07LogP3 = N3.frac (847143132054315791054325119242097847779708571260163186361) (937363535653682780420233221189846853371143434728448922923032249) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP2 = N3.frac (89530538404202604903198086035082493841) (957793833644892520979948496124698008666001) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (957793833644892520979948496124698008666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (937363535653682780420233221189846853371143434728448922923032249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89530538404202604903198086035082493841 : Int) * (9462057831370647721 : Int) * (937363535653682780420233221189846853371143434728448922923032249 : Int) = (847143132054315791054325119242097847779708571260163186361 : Int) * 957793833644892520979948496124698008666001 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP2 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (847143132054315791054325119242097847779708571260163186361) (937363535653682780420233221189846853371143434728448922923032249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (937363535653682780420233221189846853371143434728448922923032249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (937363535653682780420233221189846853371143434728448922923032249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847143132054315791054325119242097847779708571260163186361 : Int) * 937363535653682780420233221189846853371143434728448922923032249 = (847143132054315791054325119242097847779708571260163186361 : Int) * 937363535653682780420233221189846853371143434728448922923032249 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP2 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 2 q11EdgeS000G010082P07LogP2 q11EdgeS000G010082P07LogP3 q11EdgeS000G010082P07LogP2_exact hBridge19
theorem q11EdgeS000G010082P07LogP4_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P07LogP4 := by
  have hBridge1 : q11EdgeS000G010082P07LogP4 = N3.frac (8015717306946397519349270937113298518092374264128602507826758026103802933281) (917369027768180048500721936107593614607785150295921714533474885934258060495573332001) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP3 = N3.frac (847143132054315791054325119242097847779708571260163186361) (937363535653682780420233221189846853371143434728448922923032249) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (937363535653682780420233221189846853371143434728448922923032249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917369027768180048500721936107593614607785150295921714533474885934258060495573332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847143132054315791054325119242097847779708571260163186361 : Int) * (9462057831370647721 : Int) * (917369027768180048500721936107593614607785150295921714533474885934258060495573332001 : Int) = (8015717306946397519349270937113298518092374264128602507826758026103802933281 : Int) * 937363535653682780420233221189846853371143434728448922923032249 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP3 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (8015717306946397519349270937113298518092374264128602507826758026103802933281) (917369027768180048500721936107593614607785150295921714533474885934258060495573332001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917369027768180048500721936107593614607785150295921714533474885934258060495573332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917369027768180048500721936107593614607785150295921714533474885934258060495573332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8015717306946397519349270937113298518092374264128602507826758026103802933281 : Int) * 917369027768180048500721936107593614607785150295921714533474885934258060495573332001 = (8015717306946397519349270937113298518092374264128602507826758026103802933281 : Int) * 917369027768180048500721936107593614607785150295921714533474885934258060495573332001 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP3 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 3 q11EdgeS000G010082P07LogP3 q11EdgeS000G010082P07LogP4 q11EdgeS000G010082P07LogP3_exact hBridge19
theorem q11EdgeS000G010082P07LogP5_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P07LogP5 := by
  have hBridge1 : q11EdgeS000G010082P07LogP5 = N3.frac (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601) (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP4 = N3.frac (8015717306946397519349270937113298518092374264128602507826758026103802933281) (917369027768180048500721936107593614607785150295921714533474885934258060495573332001) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (917369027768180048500721936107593614607785150295921714533474885934258060495573332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8015717306946397519349270937113298518092374264128602507826758026103802933281 : Int) * (9462057831370647721 : Int) * (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 : Int) = (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601 : Int) * 917369027768180048500721936107593614607785150295921714533474885934258060495573332001 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP4 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601) (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601 : Int) * 897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 = (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601 : Int) * 897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP4 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 4 q11EdgeS000G010082P07LogP4 q11EdgeS000G010082P07LogP5 q11EdgeS000G010082P07LogP4_exact hBridge19
theorem q11EdgeS000G010082P07LogP6_exact : (q11EdgeS000G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P07LogP6 := by
  have hBridge1 : q11EdgeS000G010082P07LogP6 = N3.frac (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321) (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001) := rfl
  have hBridge2 : q11EdgeS000G010082P07LogP5 = N3.frac (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601) (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249) := rfl
  have hBridge3 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hInt4 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge8 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge10 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge9.trans hBridge8
  have hInt11 : (897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75845180718245398697197682804360455453209223501804521538746733142678463488926089640164717702601 : Int) * (9462057831370647721 : Int) * (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 : Int) = (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321 : Int) * 897801014332671724407173850309127283200216243391352218386495139995967005715073356457876873885722392866249 * 978669420000897198249 := rfl
  have hBridge15 : (q11EdgeS000G010082P07LogP5 * (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321) (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321 : Int) * 878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 = (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321 : Int) * 878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 := rfl
  have hBridge19 : (q11EdgeS000G010082P07LogP5 * (q11EdgeS000G010082P07LogY ^ 2)) = q11EdgeS000G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07LogY ^ 2) 5 q11EdgeS000G010082P07LogP5 q11EdgeS000G010082P07LogP6 q11EdgeS000G010082P07LogP5_exact hBridge19
def q11EdgeS000G010082P07LogPositive : QI := ⟨((272599059309 : Rat) / 549755813888), ((545198118621 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P07LogPositive_exact : logPos q11EdgeS000G010082P07LogArgument q11EdgeS000G010082P07LogK = q11EdgeS000G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P07LogArgument q11EdgeS000G010082P07LogK q11EdgeS000G010082P07LogDown q11EdgeS000G010082P07LogUp q11EdgeS000G010082P07LogY q11EdgeS000G010082P07LogH0 q11EdgeS000G010082P07LogP6 q11EdgeS000G010082P07LogPositive
    q11EdgeS000G010082P07LogDown_exact q11EdgeS000G010082P07LogUp_exact q11EdgeS000G010082P07LogY_exact q11EdgeS000G010082P07LogH0_exact q11EdgeS000G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07LogDown = N3.frac (14103823373) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G010082P07LogUp = N3.frac (902644695873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P07LogY = N3.frac (-3076045811) (31283692557) := rfl
  have hBridge7 : q11EdgeS000G010082P07LogH0 = N3.frac (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076) (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955) := rfl
  have hBridge8 : q11EdgeS000G010082P07LogP6 = N3.frac (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321) (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (14103823373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14103823372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (31283692557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31283692556 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3076045811 : Int) * 1 < (0 : Int) * 31283692557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3076045810 rfl
  have hBridge16 : q11EdgeS000G010082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082P07LogY) = N3.frac (3076045811) (31283692557) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3076045811) (31283692557))
  have hInt18 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3076045811 : Int) * (115591285457605004057948795889365360576782059115124988946431085483945311328781838881091250649394213851671076 : Int) * (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) = (-355564089419971090825091394847976336850714996801034588990090643903072882665990219223057668668820101206070988679662636 : Int) * 31283692557 * 115217796839359537965587310789671334677361084568556868026266876299482432400101080745427532148667707084501955 := rfl
  have hBridge22 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0) = N3.frac (-355564089419971090825091394847976336850714996801034588990090643903072882665990219223057668668820101206070988679662636) (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-355564089419971090825091394847976336850714996801034588990090643903072882665990219223057668668820101206070988679662636 : Int) * (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) = (-711128178839942181650182789695952673701429993602069177980181287806145765331980438446115337337640202412141977359325272 : Int) * 1 * 3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) = N3.frac (-711128178839942181650182789695952673701429993602069177980181287806145765331980438446115337337640202412141977359325272) (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27487428915278440975314761826540258328281076891975446076871994251098581527912259223997700313576638415773023504632999704664662314456578557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3076045811 : Int) * (717651486186795922704587332479905578685682078992932736484030181554179885605969628587880703130368883799508416422321 : Int) * (27487428915278440975314761826540258328281076891975446076871994251098581527912259223997700313576638415773023504632999704664662314456578557 : Int) = (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 31283692557 * 878650397973173029073978372895830345897267311901598869714016613524750460867158918486672951405473640480931910362559688693998001 := rfl
  have hBridge32 : ((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) = N3.frac (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331) (27487428915278440975314761826540258328281076891975446076871994251098581527912259223997700313576638415773023504632999704664662314456578557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (31283692557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3076045811 : Int) * (-3076045811 : Int) * (978669420000897198249 : Int) = (9462057831370647721 : Int) * 31283692557 * 31283692557 := rfl
  have hBridge37 : (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) = N3.frac (9462057831370647721) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082P07LogY ^ 2) = (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogY) := pow_two q11EdgeS000G010082P07LogY
  have hBridge39 : (q11EdgeS000G010082P07LogY ^ 2) = N3.frac (9462057831370647721) (978669420000897198249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 978669420000897198249 - (9462057831370647721 : Int) * 1) * (978669420000897198249 : Int) = (969207362169526550528 : Int) * 1 * 978669420000897198249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2)) = N3.frac (969207362169526550528) (978669420000897198249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27487428915278440975314761826540258328281076891975446076871994251098581527912259223997700313576638415773023504632999704664662314456578557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (978669420000897198249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27221672535527844574028438849461124949046793664001824902792688347447303620676557878372740922825649889029221860501732751677517057862139904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (969207362169526550528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 978669420000897198249 * (27221672535527844574028438849461124949046793664001824902792688347447303620676557878372740922825649889029221860501732751677517057862139904 : Int) = (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 27487428915278440975314761826540258328281076891975446076871994251098581527912259223997700313576638415773023504632999704664662314456578557 * (969207362169526550528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))) = N3.frac (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331) (27221672535527844574028438849461124949046793664001824902792688347447303620676557878372740922825649889029221860501732751677517057862139904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27221672535527844574028438849461124949046793664001824902792688347447303620676557878372740922825649889029221860501732751677517057862139904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * (13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 : Int) = (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 1 * 27221672535527844574028438849461124949046793664001824902792688347447303620676557878372740922825649889029221860501732751677517057862139904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2)))) = N3.frac (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331) (13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G010082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G010082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G010082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902644695873 : Int) * 17179869184 - (14103823373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902644695872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14103823373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (902644695872 : Int) = (1 : Int) * 1099511627776 * (14103823373 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) / q11EdgeS000G010082P07LogDown) = N3.frac (1) (902644695872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-711128178839942181650182789695952673701429993602069177980181287806145765331980438446115337337640202412141977359325272 : Int) * 13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 - (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935) * (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) = (-1033845999567669432483958305566895730486260001584962546441107970203275489156844155241235656909901220006914367854482307167707050389337737859 : Int) * 3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 * 13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) = N3.frac (-1033845999567669432483958305566895730486260001584962546441107970203275489156844155241235656909901220006914367854482307167707050389337737859) (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1033845999567669432483958305566895730486260001584962546441107970203275489156844155241235656909901220006914367854482307167707050389337737859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) * (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Int) = (247799341420824148158525334839926024497135386157391329541860128737855560051554521832869336635135780976784924491179145334144555732135676060111194816297709 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogK : Rat) * L2.lo)) = N3.frac (247799341420824148158525334839926024497135386157391329541860128737855560051554521832869336635135780976784924491179145334144555732135676060111194816297709) (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-711128178839942181650182789695952673701429993602069177980181287806145765331980438446115337337640202412141977359325272 : Int) * 13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 + (2207528847842817961547325654558477796991623244763981842666467908367304506658702072610976282231905791896223628195124118947331 : Int) * 3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935) * (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) = (-1033845999565969635271119335736504289732249973681278996542639704184422308867401330771108456313990768269595800394722214973996804817748292989 : Int) * 3604438133417410102501002676684486925122416957718810048504556358585758273427297825763387299262154165585689979685448935 * 13610836267763922287014219424730562474523396832000912451396344173723651810338278939186370461412824944514610930250866375838758528931069952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) = N3.frac (-1033845999565969635271119335736504289732249973681278996542639704184422308867401330771108456313990768269595800394722214973996804817748292989) (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902644695872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1033845999565969635271119335736504289732249973681278996542639704184422308867401330771108456313990768269595800394722214973996804817748292989 : Int) * 902644695872 + (1 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) * (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) = (-1033845999560164281307313187821281109368411848786051353431435415213536092642233325547709080065751147762903531492834449793367839489159656829 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 * 902644695872 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) / q11EdgeS000G010082P07LogDown)) = N3.frac (-1033845999560164281307313187821281109368411848786051353431435415213536092642233325547709080065751147762903531492834449793367839489159656829) (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1033845999560164281307313187821281109368411848786051353431435415213536092642233325547709080065751147762903531492834449793367839489159656829 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520) * (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Int) = (247799341421539895150816336132031101401274773982158676835939343098098379628618885522331062136304061543534267313186495776838012010776867979886005801256211 : Int) * 5240171963089110080500474478521266552691507780320351293787592506883605946980237391586752627643937603638125208146583554697922033638461931520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) / q11EdgeS000G010082P07LogDown)) + ((q11EdgeS000G010082P07LogK : Rat) * L2.hi)) = N3.frac (247799341421539895150816336132031101401274773982158676835939343098098379628618885522331062136304061543534267313186495776838012010776867979886005801256211) (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545198118618 : Int) * 499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 ≤ (247799341420824148158525334839926024497135386157391329541860128737855560051554521832869336635135780976784924491179145334144555732135676060111194816297709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367068551243606423298131900772728473999447873289524418565483959969264754880419225598821867407515245660069011089656794569037000082358236027747316409565184 rfl
  have hInt115 : (247799341420824148158525334839926024497135386157391329541860128737855560051554521832869336635135780976784924491179145334144555732135676060111194816297709 : Int) * 1099511627776 < ((545198118618 : Int)+1) * 499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132673190231413993009362689845525858799653744554137013108290044669751010021718281991162323308650068407592770998297111938256895032393763972252683590434815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogK : Rat) * L2.lo))) = N3.frac (545198118618) 1099511627776 := root129_rdn_cert (545198118618 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545198118621 : Int)-1) * 499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 < (247799341421539895150816336132031101401274773982158676835939343098098379628618885522331062136304061543534267313186495776838012010776867979886005801256211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154557208863220544842515084040180828007346509408747503535752962485151620797874993458079041620822364728308767996505300266713559009275065462195702240116735 rfl
  have hInt119 : (247799341421539895150816336132031101401274773982158676835939343098098379628618885522331062136304061543534267313186495776838012010776867979886005801256211 : Int) * 1099511627776 ≤ (545198118621 : Int) * 499741741475020416307494590618254332799101617843661431673774004639015764902137507589984190716165314067661782087953906507293895114752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345184532611799871464979506578073504791755108434913928138021042153864144104262514131905149095342949339353014091448606240580336105476934537804297759883264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) / q11EdgeS000G010082P07LogDown)) + ((q11EdgeS000G010082P07LogK : Rat) * L2.hi))) = N3.frac (545198118621) 1099511627776 := root129_rup_cert (545198118621 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082P07LogPositive.lo = N3.frac (272599059309) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G010082P07LogPositive.hi = N3.frac (545198118621) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545198118618 : Int) * 549755813888 = (272599059309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogK : Rat) * L2.lo))) = q11EdgeS000G010082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545198118621 : Int) * 1099511627776 = (545198118621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082P07LogY * q11EdgeS000G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082P07LogY) * q11EdgeS000G010082P07LogP6) / ((1 : Rat) - (q11EdgeS000G010082P07LogY ^ 2))))) + ((q11EdgeS000G010082P07LogUp - q11EdgeS000G010082P07LogDown) / q11EdgeS000G010082P07LogDown)) + ((q11EdgeS000G010082P07LogK : Rat) * L2.hi))) = q11EdgeS000G010082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082P07LogValue : QI := ⟨((272599059309 : Rat) / 549755813888), ((545198118621 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082P07LogValue_exact : logI q11EdgeS000G010082P07LogArgument = q11EdgeS000G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P07LogArgument q11EdgeS000G010082P07LogK q11EdgeS000G010082P07LogPositive q11EdgeS000G010082P07LogValue q11EdgeS000G010082P07LogK_exact q11EdgeS000G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07LogArgument = N3.frac (641450832580954264960361930338654852109369) (390675673548030154674080830235756344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390675673548030154674080830235756344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390675673548030154674080830235756344140624 rfl
  have hInt7 : (0 : Int) * 390675673548030154674080830235756344140625 < (641450832580954264960361930338654852109369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641450832580954264960361930338654852109368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P07LogPositive.lo = N3.frac (272599059309) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082P07LogPositive.hi = N3.frac (545198118621) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082P07LogValue.lo = N3.frac (272599059309) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082P07LogValue.hi = N3.frac (545198118621) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272599059309 : Int) * 549755813888 = (272599059309 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082P07LogPositive.lo = q11EdgeS000G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545198118621 : Int) * 1099511627776 = (545198118621 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082P07LogPositive.hi = q11EdgeS000G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P07AtanMagnitude : Rat := ((800823306549661135787 : Rat) / 11526676356250000000)
def q11EdgeS000G010082P07AtanReduced : Rat := ((11526676356250000000 : Rat) / 800823306549661135787)
def q11EdgeS000G010082P07AtanRatio : Rat := ((11526676356250000000 : Rat) / 800823306549661135787)
def q11EdgeS000G010082P07AtanDown : Rat := ((1978232055 : Rat) / 137438953472)
def q11EdgeS000G010082P07AtanUp : Rat := ((15825856441 : Rat) / 1099511627776)
def q11EdgeS000G010082P07AtanIndex : Nat := 0
theorem q11EdgeS000G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P07AtanArgument = q11EdgeS000G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P07AtanArgument = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11526676356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11526676356249999999 rfl
  have hInt5 : (0 : Int) * 11526676356250000000 ≤ (800823306549661135787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800823306549661135787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P07AtanMagnitude = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hInt8 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800823306549661135787 : Int) * 11526676356250000000 = (800823306549661135787 : Int) * 11526676356250000000 := rfl
  have hBridge11 : q11EdgeS000G010082P07AtanArgument = q11EdgeS000G010082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P07AtanMagnitude = q11EdgeS000G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P07AtanMagnitude = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11526676356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11526676356249999999 rfl
  have hInt5 : (1 : Int) * 11526676356250000000 < (800823306549661135787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789296630193411135786 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11526676356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11526676356250000000 * (800823306549661135787 : Int) = (11526676356250000000 : Int) * 1 * (800823306549661135787 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P07AtanMagnitude) = N3.frac (11526676356250000000) (800823306549661135787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P07AtanReduced = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hInt14 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11526676356250000000 : Int) * 800823306549661135787 = (11526676356250000000 : Int) * 800823306549661135787 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P07AtanMagnitude) = q11EdgeS000G010082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P07AtanIndex_exact : atIdx q11EdgeS000G010082P07AtanReduced = q11EdgeS000G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P07AtanReduced = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800823306549661135787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800823306549661135786 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11526676356250000000 : Int) * 8 < (1 : Int) * 800823306549661135787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708609895699661135786 rfl
  have hBridge13 : q11EdgeS000G010082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P07AtanIndex]
theorem q11EdgeS000G010082P07AtanRatio_exact : (q11EdgeS000G010082P07AtanReduced - (q11EdgeS000G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P07AtanReduced * ((q11EdgeS000G010082P07AtanIndex : Rat) / 4)) = q11EdgeS000G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P07AtanReduced = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11526676356250000000 : Int) * 1 - (0 : Int) * 800823306549661135787) * (800823306549661135787 : Int) = (11526676356250000000 : Int) * 800823306549661135787 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P07AtanReduced - ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (11526676356250000000) (800823306549661135787) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11526676356250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800823306549661135787 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P07AtanReduced * ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P07AtanReduced * ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11526676356250000000 : Int) * 1 * (800823306549661135787 : Int) = (11526676356250000000 : Int) * 800823306549661135787 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P07AtanReduced - ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P07AtanReduced * ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11526676356250000000) (800823306549661135787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P07AtanRatio = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hInt35 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800823306549661135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11526676356250000000 : Int) * 800823306549661135787 = (11526676356250000000 : Int) * 800823306549661135787 := rfl
  have hBridge38 : ((q11EdgeS000G010082P07AtanReduced - ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P07AtanReduced * ((q11EdgeS000G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P07AtanDown_exact : rdn q11EdgeS000G010082P07AtanRatio = q11EdgeS000G010082P07AtanDown := by
  have hBridge1 : q11EdgeS000G010082P07AtanRatio = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hInt2 : 0 < (800823306549661135787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15825856440 : Int) * 800823306549661135787 ≤ (11526676356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46521105587591581720 rfl
  have hInt4 : (11526676356250000000 : Int) * 1099511627776 < ((15825856440 : Int)+1) * 800823306549661135787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754302200962069554066 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P07AtanRatio) = N3.frac (15825856440) 1099511627776 := root129_rdn_cert (15825856440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15825856440 : Int) * 137438953472 = (1978232055 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P07AtanRatio) = q11EdgeS000G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P07AtanUp_exact : rup q11EdgeS000G010082P07AtanRatio = q11EdgeS000G010082P07AtanUp := by
  have hBridge1 : q11EdgeS000G010082P07AtanRatio = N3.frac (11526676356250000000) (800823306549661135787) := rfl
  have hInt2 : 0 < (800823306549661135787 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15825856441 : Int)-1) * 800823306549661135787 < (11526676356250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46521105587591581719 rfl
  have hInt4 : (11526676356250000000 : Int) * 1099511627776 ≤ (15825856441 : Int) * 800823306549661135787 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754302200962069554067 rfl
  have hBridge5 : (rup q11EdgeS000G010082P07AtanRatio) = N3.frac (15825856441) 1099511627776 := root129_rup_cert (15825856441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P07AtanUp = N3.frac (15825856441) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15825856441 : Int) * 1099511627776 = (15825856441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P07AtanRatio) = q11EdgeS000G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P07AtanH0 : Rat := ((185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673 : Rat) / (77 * 2 ^ 370))
def q11EdgeS000G010082P07AtanH1 : Rat := ((9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477 : Rat) / (231 * 2 ^ 296))
def q11EdgeS000G010082P07AtanH2 : Rat := ((518902186547195813847759806867179887670153181876558289749515893483533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G010082P07AtanH3 : Rat := ((3924298817725354487005439520346228196419282791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G010082P07AtanH4 : Rat := ((207748904627693523695399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P07AtanP1 : Rat := ((3913402063429523025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G010082P07AtanP2 : Rat := ((15314715710054448553466491179005150625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G010082P07AtanP3 : Rat := ((59932640060563611830260742038681860270842848162030640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G010082P07AtanP4 : Rat := ((234540517279788532334323059480347798243793440382246206733257700278937890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G010082P07AtanP5 : Rat := ((917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G010082P07AtanP6 : Rat := ((3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G010082P07AtanH6_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 6 0 = q11EdgeS000G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P07AtanH5_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 5 1 = q11EdgeS000G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3913402063429523025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH6)) = q11EdgeS000G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 5 0 q11EdgeS000G010082P07AtanH6 q11EdgeS000G010082P07AtanH5 q11EdgeS000G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3706e458909c90f : q11EdgeS000G010082P07AtanH4 = N3.frac (207748904627693523695399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanH4_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 4 2 = q11EdgeS000G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH4 = N3.frac (207748904627693523695399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e3706e458909c90f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3913402063429523025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-3913402063429523025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH5) = N3.frac (-3913402063429523025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-3913402063429523025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207748904627693523695399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH5)) = N3.frac (207748904627693523695399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207748904627693523695399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207748904627693523695399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH5)) = q11EdgeS000G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 4 1 q11EdgeS000G010082P07AtanH5 q11EdgeS000G010082P07AtanH4 q11EdgeS000G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e9a6d9240243e551 : q11EdgeS000G010082P07AtanH3 = N3.frac (3924298817725354487005439520346228196419282791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanH3_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 3 3 = q11EdgeS000G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH3 = N3.frac (3924298817725354487005439520346228196419282791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e9a6d9240243e551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH4 = N3.frac (207748904627693523695399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e3706e458909c90f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3913402063429523025 : Int) * (207748904627693523695399 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-90333888005026557835270805697632661895775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH4) = N3.frac (-90333888005026557835270805697632661895775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-90333888005026557835270805697632661895775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924298817725354487005439520346228196419282791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH4)) = N3.frac (3924298817725354487005439520346228196419282791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924298817725354487005439520346228196419282791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924298817725354487005439520346228196419282791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH4)) = q11EdgeS000G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 3 2 q11EdgeS000G010082P07AtanH4 q11EdgeS000G010082P07AtanH3 q11EdgeS000G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05a7a37af1d5557e : q11EdgeS000G010082P07AtanH2 = N3.frac (518902186547195813847759806867179887670153181876558289749515893483533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanH2_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 2 4 = q11EdgeS000G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH2 = N3.frac (518902186547195813847759806867179887670153181876558289749515893483533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05a7a37af1d5557e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH3 = N3.frac (3924298817725354487005439520346228196419282791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e9a6d9240243e551
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3913402063429523025 : Int) * (3924298817725354487005439520346228196419282791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-15357359090800439916046711589600559472369651469546102345720762775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH3) = N3.frac (-15357359090800439916046711589600559472369651469546102345720762775) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-15357359090800439916046711589600559472369651469546102345720762775 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518902186547195813847759806867179887670153181876558289749515893483533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH3)) = N3.frac (518902186547195813847759806867179887670153181876558289749515893483533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518902186547195813847759806867179887670153181876558289749515893483533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518902186547195813847759806867179887670153181876558289749515893483533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH3)) = q11EdgeS000G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 2 3 q11EdgeS000G010082P07AtanH3 q11EdgeS000G010082P07AtanH2 q11EdgeS000G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3b8820bed29c8caf : q11EdgeS000G010082P07AtanH1 = N3.frac (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanH1_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 1 5 = q11EdgeS000G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH1 = N3.frac (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3b8820bed29c8caf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH2 = N3.frac (518902186547195813847759806867179887670153181876558289749515893483533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_05a7a37af1d5557e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3913402063429523025 : Int) * (518902186547195813847759806867179887670153181876558289749515893483533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-406134577510377476324330609470746004223898520810596363867700348802356971516640776369465 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH2) = N3.frac (-406134577510377476324330609470746004223898520810596363867700348802356971516640776369465) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-406134577510377476324330609470746004223898520810596363867700348802356971516640776369465 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH2)) = N3.frac (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH2)) = q11EdgeS000G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 1 4 q11EdgeS000G010082P07AtanH2 q11EdgeS000G010082P07AtanH1 q11EdgeS000G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5bd216bf158a986a : q11EdgeS000G010082P07AtanH0 = N3.frac (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanH0_exact : hsum (-q11EdgeS000G010082P07AtanDown ^ 2) 0 6 = q11EdgeS000G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge8 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (-3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P07AtanH0 = N3.frac (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5bd216bf158a986a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P07AtanH1 = N3.frac (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3b8820bed29c8caf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3913402063429523025 : Int) * (9802017232377183157737921883641720162047519948954886417094822811471552934196507976178491477 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-12786411487652203685457737854555665999900316177493282720270835486478071774773527893038857817561510216712585975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH1) = N3.frac (-12786411487652203685457737854555665999900316177493282720270835486478071774773527893038857817561510216712585975) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-12786411487652203685457737854555665999900316177493282720270835486478071774773527893038857817561510216712585975 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH1)) = N3.frac (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P07AtanDown ^ 2)) * q11EdgeS000G010082P07AtanH1)) = q11EdgeS000G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P07AtanDown ^ 2) 0 5 q11EdgeS000G010082P07AtanH1 q11EdgeS000G010082P07AtanH0 q11EdgeS000G010082P07AtanH1_exact hBridge33
theorem q11EdgeS000G010082P07AtanP0_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1891262e2845f47d : q11EdgeS000G010082P07AtanP1 = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP1_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP1 = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1891262e2845f47d
  have hBridge2 : q11EdgeS000G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP0 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3913402063429523025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (3913402063429523025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP0 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 0 q11EdgeS000G010082P07AtanP0 q11EdgeS000G010082P07AtanP1 q11EdgeS000G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_138894e5a0ba131a : q11EdgeS000G010082P07AtanP2 = N3.frac (15314715710054448553466491179005150625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP2_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP2 = N3.frac (15314715710054448553466491179005150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_138894e5a0ba131a
  have hBridge2 : q11EdgeS000G010082P07AtanP1 = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1891262e2845f47d
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3913402063429523025 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (15314715710054448553466491179005150625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP1 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (15314715710054448553466491179005150625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15314715710054448553466491179005150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (15314715710054448553466491179005150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP1 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 1 q11EdgeS000G010082P07AtanP1 q11EdgeS000G010082P07AtanP2 q11EdgeS000G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09a2b5a3783ac1ca : q11EdgeS000G010082P07AtanP3 = N3.frac (59932640060563611830260742038681860270842848162030640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP3_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP3 = N3.frac (59932640060563611830260742038681860270842848162030640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_09a2b5a3783ac1ca
  have hBridge2 : q11EdgeS000G010082P07AtanP2 = N3.frac (15314715710054448553466491179005150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_138894e5a0ba131a
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15314715710054448553466491179005150625 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (59932640060563611830260742038681860270842848162030640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP2 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (59932640060563611830260742038681860270842848162030640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59932640060563611830260742038681860270842848162030640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (59932640060563611830260742038681860270842848162030640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP2 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 2 q11EdgeS000G010082P07AtanP2 q11EdgeS000G010082P07AtanP3 q11EdgeS000G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c64b638bbbcb5e4a : q11EdgeS000G010082P07AtanP4 = N3.frac (234540517279788532334323059480347798243793440382246206733257700278937890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP4_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP4 = N3.frac (234540517279788532334323059480347798243793440382246206733257700278937890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c64b638bbbcb5e4a
  have hBridge2 : q11EdgeS000G010082P07AtanP3 = N3.frac (59932640060563611830260742038681860270842848162030640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_09a2b5a3783ac1ca
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59932640060563611830260742038681860270842848162030640625 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (234540517279788532334323059480347798243793440382246206733257700278937890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP3 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (234540517279788532334323059480347798243793440382246206733257700278937890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234540517279788532334323059480347798243793440382246206733257700278937890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (234540517279788532334323059480347798243793440382246206733257700278937890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP3 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 3 q11EdgeS000G010082P07AtanP3 q11EdgeS000G010082P07AtanP4 q11EdgeS000G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02fadb28125b0f7a : q11EdgeS000G010082P07AtanP5 = N3.frac (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP5_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP5 = N3.frac (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_02fadb28125b0f7a
  have hBridge2 : q11EdgeS000G010082P07AtanP4 = N3.frac (234540517279788532334323059480347798243793440382246206733257700278937890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c64b638bbbcb5e4a
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234540517279788532334323059480347798243793440382246206733257700278937890625 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP4 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP4 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 4 q11EdgeS000G010082P07AtanP4 q11EdgeS000G010082P07AtanP5 q11EdgeS000G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa10d14210fd414f : q11EdgeS000G010082P07AtanP6 = N3.frac (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanP6_exact : (q11EdgeS000G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P07AtanP6 = N3.frac (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_aa10d14210fd414f
  have hBridge2 : q11EdgeS000G010082P07AtanP5 = N3.frac (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_02fadb28125b0f7a
  have hBridge3 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1978232055 : Int) * (1978232055 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (3913402063429523025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P07AtanDown ^ 2) = (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanDown) := pow_two q11EdgeS000G010082P07AtanDown
  have hBridge10 : (q11EdgeS000G010082P07AtanDown ^ 2) = N3.frac (3913402063429523025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (917851344280552143107961608447413533440022940891513659991994721993075432149096105943369140625 : Int) * (3913402063429523025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P07AtanP5 * (q11EdgeS000G010082P07AtanDown ^ 2)) = N3.frac (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P07AtanP5 * (q11EdgeS000G010082P07AtanDown ^ 2)) = q11EdgeS000G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P07AtanDown ^ 2) 5 q11EdgeS000G010082P07AtanP5 q11EdgeS000G010082P07AtanP6 q11EdgeS000G010082P07AtanP5_exact hBridge19
def q11EdgeS000G010082P07AtanSeries : QI := ⟨((89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Rat) / (1001 * 2 ^ 481)), ((89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS000G010082P07AtanShifted : QI := ⟨((89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Rat) / (1001 * 2 ^ 481)), ((89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS000G010082P07AtanPositive : QI := ⟨((927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Rat) / (95462799072265625 * 2 ^ 481)), ((927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G010082P07AtanValue : QI := ⟨((855642031251 : Rat) / 549755813888), ((213910507813 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_18085f84ec513a51 : q11EdgeS000G010082P07AtanSeries.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a183b7fd6be82fe2 : q11EdgeS000G010082P07AtanSeries.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanSeries_exact : atser q11EdgeS000G010082P07AtanRatio = q11EdgeS000G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P07AtanRatio q11EdgeS000G010082P07AtanDown q11EdgeS000G010082P07AtanUp q11EdgeS000G010082P07AtanH0 q11EdgeS000G010082P07AtanP6 q11EdgeS000G010082P07AtanSeries
    q11EdgeS000G010082P07AtanDown_exact q11EdgeS000G010082P07AtanUp_exact q11EdgeS000G010082P07AtanH0_exact q11EdgeS000G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07AtanDown = N3.frac (1978232055) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G010082P07AtanUp = N3.frac (15825856441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P07AtanH0 = N3.frac (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5bd216bf158a986a
  have hBridge7 : q11EdgeS000G010082P07AtanP6 = N3.frac (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_aa10d14210fd414f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1978232055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1978232055 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1978232055 : Int) * (185165099155063550148944308357791090268517917300145711882808207687885139140461873022332699766824681186445296401673 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (366299534615800130466741655203186743762580701344987303417365599865271817405796824718118277553423609888181516845765684228015 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) = N3.frac (366299534615800130466741655203186743762580701344987303417365599865271817405796824718118277553423609888181516845765684228015) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1978232055 : Int) * (3591921344629074293513467395400870920422503877961273925846471852601395916661389013253909366532928501347900390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) = N3.frac (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat)) = N3.frac (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((366299534615800130466741655203186743762580701344987303417365599865271817405796824718118277553423609888181516845765684228015 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) - ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat))) = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((366299534615800130466741655203186743762580701344987303417365599865271817405796824718118277553423609888181516845765684228015 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7105653942983936852404819775779362429697151314744800128745183627471316540085668326843703362940183374389527259681396484375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (89949633537941003880824221559483828438276590479546395984040683670055257664054651491548104139945942491186986239981988798849892987374175063703755755 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) + ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat))) = N3.frac (89949633537941003880824221559483828438276590479546395984040683670055257664054651491548104139945942491186986239981988798849892987374175063703755755) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15825856441 : Int) * 137438953472 - (1978232055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G010082P07AtanUp - q11EdgeS000G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((89949633537941003880824221559483828438276590479546395984040683670055257664054651491548104139945942491186986239981988798849892987374175063703755755 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) + ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P07AtanUp - q11EdgeS000G010082P07AtanDown)) = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P07AtanSeries.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18085f84ec513a51
  have hBridge52 : q11EdgeS000G010082P07AtanSeries.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a183b7fd6be82fe2
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) - ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat))) = q11EdgeS000G010082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanH0) + ((q11EdgeS000G010082P07AtanDown * q11EdgeS000G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P07AtanUp - q11EdgeS000G010082P07AtanDown)) = q11EdgeS000G010082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e72189e8a11b61e : q11EdgeS000G010082P07AtanShifted.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_497348d9d04e47e0 : q11EdgeS000G010082P07AtanShifted.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanShifted_exact : atanS q11EdgeS000G010082P07AtanReduced = q11EdgeS000G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P07AtanReduced q11EdgeS000G010082P07AtanRatio q11EdgeS000G010082P07AtanIndex q11EdgeS000G010082P07AtanSeries q11EdgeS000G010082P07AtanShifted
    q11EdgeS000G010082P07AtanIndex_exact q11EdgeS000G010082P07AtanRatio_exact q11EdgeS000G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07AtanSeries.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_18085f84ec513a51
  have hBridge5 : q11EdgeS000G010082P07AtanSeries.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a183b7fd6be82fe2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P07AtanSeries.lo) = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P07AtanSeries.hi) = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P07AtanShifted.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e72189e8a11b61e
  have hBridge17 : q11EdgeS000G010082P07AtanShifted.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_497348d9d04e47e0
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P07AtanSeries.lo) = q11EdgeS000G010082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P07AtanSeries.hi) = q11EdgeS000G010082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a273975e1c926c6 : q11EdgeS000G010082P07AtanPositive.lo = N3.frac (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab127cbdf9582fe1 : q11EdgeS000G010082P07AtanPositive.hi = N3.frac (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P07AtanPositive_exact : atanP q11EdgeS000G010082P07AtanMagnitude = q11EdgeS000G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P07AtanMagnitude q11EdgeS000G010082P07AtanReduced q11EdgeS000G010082P07AtanShifted q11EdgeS000G010082P07AtanPositive
    q11EdgeS000G010082P07AtanReduced_exact q11EdgeS000G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07AtanMagnitude = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11526676356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11526676356249999999 rfl
  have hInt7 : (1 : Int) * 11526676356250000000 < (800823306549661135787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789296630193411135786 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P07AtanShifted.lo = N3.frac (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4e72189e8a11b61e
  have hBridge24 : q11EdgeS000G010082P07AtanShifted.hi = N3.frac (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_497348d9d04e47e0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (89949633543625109841917209820732837279650750939608856937540725688350348987334494674372411337207795942471965373781389456098896456995019878002531307 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P07AtanShifted.hi) = N3.frac (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (89949633537941003880823127288776608912001320137300925962226510308752786964834824733269473557198769298264652309664096010610237000176184128645162005 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P07AtanShifted.lo) = N3.frac (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P07AtanPositive.lo = N3.frac (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a273975e1c926c6
  have hBridge46 : q11EdgeS000G010082P07AtanPositive.hi = N3.frac (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab127cbdf9582fe1
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P07AtanShifted.hi) = q11EdgeS000G010082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P07AtanShifted.lo) = q11EdgeS000G010082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P07AtanValue_exact : atanI q11EdgeS000G010082P07AtanArgument = q11EdgeS000G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P07AtanArgument q11EdgeS000G010082P07AtanMagnitude q11EdgeS000G010082P07AtanPositive q11EdgeS000G010082P07AtanValue
    q11EdgeS000G010082P07AtanMagnitude_exact q11EdgeS000G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07AtanArgument = N3.frac (800823306549661135787) (11526676356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11526676356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11526676356249999999 rfl
  have hInt7 : (0 : Int) * 11526676356250000000 ≤ (800823306549661135787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800823306549661135787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P07AtanPositive.lo = N3.frac (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a273975e1c926c6
  have hBridge10 : q11EdgeS000G010082P07AtanPositive.hi = N3.frac (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab127cbdf9582fe1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711284062502 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 489297452227628284058661207673060387100628903683283257845095031283028882422322189907835269358373979314248428145372395036250268150088929185435028599329765873156096 rfl
  have hInt13 : (927650446013995209506027811278189003612549516152612791409227318085120307305069393246365823268879804339456576012378603683707515845095039184808811594692292991202821 : Int) * 1099511627776 < ((1711284062502 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106724256998275841844082861812214780756416601994442748092484336656919602104995884459769255095085848706035606212180711179864429049726358135960171400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P07AtanPositive.lo) = N3.frac (1711284062502) 1099511627776 := root129_rdn_cert (1711284062502 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711284062504 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 489297455504407025162808561754625061064094252411523810584312837146316448175429454302384486590700264064179964285528517491149953502315402987866307045711621990121471 rfl
  have hInt17 : (927650446014537288095690628806019061767969745022292960104282105033102515866260935977360325230167768254481483806928817314078469122429644978241123943873437298903547 : Int) * 1099511627776 ≤ (1711284062504 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106724253721497100739935507730650106792951253266202195353266530793632036351888620065220037862759563956104070072024588724964743697499884333528892954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G010082P07AtanPositive.hi) = N3.frac (1711284062504) 1099511627776 := root129_rup_cert (1711284062504 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P07AtanValue.lo = N3.frac (855642031251) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G010082P07AtanValue.hi = N3.frac (213910507813) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711284062502 : Int) * 549755813888 = (855642031251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P07AtanPositive.lo) = q11EdgeS000G010082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711284062504 : Int) * 137438953472 = (213910507813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P07AtanPositive.hi) = q11EdgeS000G010082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P07 : EV := ⟨⟨((-1027910033341 : Rat) / 1099511627776), ((-513955016669 : Rat) / 549755813888)⟩, ⟨((272599059309 : Rat) / 1099511627776), ((545198118621 : Rat) / 2199023255552)⟩, ⟨((855642031251 : Rat) / 549755813888), ((213910507813 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G010082P07AtU_exact : edge q11EdgeS000G010082P07U q11EdgeS000G010082Y = q11EdgeS000G010082P07 := by
  refine q11Edge082_exact q11EdgeS000G010082P07U q11EdgeS000G010082Y q11EdgeS000G010082P07LogArgument q11EdgeS000G010082P07AtanArgument q11EdgeS000G010082P07LogValue q11EdgeS000G010082P07AtanValue q11EdgeS000G010082P07
    q11EdgeS000G010082P07LogArgument_exact q11EdgeS000G010082P07AtanArgument_exact q11EdgeS000G010082P07LogValue_exact q11EdgeS000G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P07U = N3.frac (800823306549661135787) (625040537523791455625) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (625040537523791455625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625040537523791455624 rfl
  have hInt18 : (0 : Int) * 625040537523791455625 ≤ (800823306549661135787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800823306549661135787 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P07LogValue.lo = N3.frac (272599059309) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082P07LogValue.hi = N3.frac (545198118621) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272599059309 : Int) * (1099511627776 : Int) = (272599059309 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) = N3.frac (272599059309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545198118621 : Int) * (2199023255552 : Int) = (545198118621 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) = N3.frac (545198118621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P07AtanValue.lo = N3.frac (855642031251) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G010082P07AtanValue.hi = N3.frac (213910507813) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272599059309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826912568467 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826912568467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800823306549661135787 : Int) * (-826912568467 : Int) * (687239338838769951701404221440000 : Int) = (-662210857307215993482116621428529 : Int) * 625040537523791455625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (-662210857307215993482116621428529) (687239338838769951701404221440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (855642031251 : Int) * (4295245867742312198133776384 : Int) = (123283859637932816364609375 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.lo) = N3.frac (123283859637932816364609375) (4295245867742312198133776384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687239338838769951701404221440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-662210857307215993482116621428529 : Int) * 4295245867742312198133776384 + (123283859637932816364609375 : Int) * 687239338838769951701404221440000) * (687239338838769951701404221440000 : Int) = (-642485439765146742863779121428529 : Int) * 687239338838769951701404221440000 * 4295245867742312198133776384 := rfl
  have hBridge57 : ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.lo)) = N3.frac (-642485439765146742863779121428529) (687239338838769951701404221440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545198118621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653825136931 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653825136931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625040537523791455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800823306549661135787 : Int) * (-1653825136931 : Int) * (1374478677677539903402808442880000 : Int) = (-1324421714612029517044584259449697 : Int) * 625040537523791455625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1324421714612029517044584259449697) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073811466935578049533444096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (213910507813 : Int) * (1073811466935578049533444096 : Int) = (30820964909519224954765625 : Int) * 1000064860038066329 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.hi) = N3.frac (30820964909519224954765625) (1073811466935578049533444096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073811466935578049533444096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1324421714612029517044584259449697 : Int) * 1073811466935578049533444096 + (30820964909519224954765625 : Int) * 1374478677677539903402808442880000) * (1374478677677539903402808442880000 : Int) = (-1284970879527844909102484259449697 : Int) * 1374478677677539903402808442880000 * 1073811466935578049533444096 := rfl
  have hBridge77 : ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.hi)) = N3.frac (-1284970879527844909102484259449697) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687239338838769951701404221440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1027910033341 : Int) * 687239338838769951701404221440000 ≤ (-642485439765146742863779121428529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451122879161079304103463795818496 rfl
  have hInt80 : (-642485439765146742863779121428529 : Int) * 1099511627776 < ((-1027910033341 : Int)+1) * 687239338838769951701404221440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236116459677690647597940425621503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.lo))) = N3.frac (-1027910033341) 1099511627776 := root129_rdn_cert (-1027910033341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374478677677539903402808442880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1027910033338 : Int)-1) * 1374478677677539903402808442880000 < (-1284970879527844909102484259449697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 845526873736438754057218716336127 rfl
  have hInt84 : (-1284970879527844909102484259449697 : Int) * 1099511627776 ≤ (-1027910033338 : Int) * 1374478677677539903402808442880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 528951803941101149345589726543872 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.hi))) = N3.frac (-1027910033338) 1099511627776 := root129_rup_cert (-1027910033338 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P07.g.lo = N3.frac (-1027910033341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1027910033341 : Int) * 1099511627776 = (-1027910033341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.lo))) = q11EdgeS000G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P07.g.hi = N3.frac (-513955016669) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1027910033338 : Int) * 549755813888 = (-513955016669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P07AtanValue.hi))) = q11EdgeS000G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P07.l.lo = N3.frac (272599059309) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272599059309 : Int) * 1099511627776 = (272599059309 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.lo) = q11EdgeS000G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P07.l.hi = N3.frac (545198118621) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545198118621 : Int) * 2199023255552 = (545198118621 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P07LogValue.hi) = q11EdgeS000G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P07.a.lo = N3.frac (855642031251) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855642031251 : Int) * 549755813888 = (855642031251 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G010082P07AtanValue.lo = q11EdgeS000G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P07.a.hi = N3.frac (213910507813) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213910507813 : Int) * 137438953472 = (213910507813 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G010082P07AtanValue.hi = q11EdgeS000G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P07_exact : edge (q11EdgeS000G010082X - pinnedEdge 7) q11EdgeS000G010082Y = q11EdgeS000G010082P07 := by
  rw [q11EdgeS000G010082P07U_exact]
  exact q11EdgeS000G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
