/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082F02U : Rat := ((39342064543403239021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082F02LogArgument : Rat := ((1549420317631564291986038866514057038441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082F02AtanArgument : Rat := ((39342064543403239021 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082F02U_exact : q11EdgeS002G010082X + frequencyEdge 2 = q11EdgeS002G010082F02U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 2 + (5 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (39342064543403239021 : Int) * 8038669054133645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G010082X + frequencyEdge 2) = N3.frac (39342064543403239021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082F02U = N3.frac (39342064543403239021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39342064543403239021 : Int) * 8038669054133645000 = (39342064543403239021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X + frequencyEdge 2) = q11EdgeS002G010082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082F02LogArgument_exact : q11EdgeS002G010082F02U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082F02LogArgument := by
  have hBridge1 : q11EdgeS002G010082F02U = N3.frac (39342064543403239021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39342064543403239021 : Int) * (39342064543403239021 : Int) * (64620200161885910767461520986025000000 : Int) = (1547798042537306310030038866514057038441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082F02U * q11EdgeS002G010082F02U) = N3.frac (1547798042537306310030038866514057038441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02U ^ 2) = (q11EdgeS002G010082F02U * q11EdgeS002G010082F02U) := pow_two q11EdgeS002G010082F02U
  have hBridge8 : (q11EdgeS002G010082F02U ^ 2) = N3.frac (1547798042537306310030038866514057038441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1547798042537306310030038866514057038441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082F02U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082F02LogArgument = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 = (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082F02U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082F02AtanArgument_exact : q11EdgeS002G010082F02U / q11EdgeS002G010082Y = q11EdgeS002G010082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G010082F02U = N3.frac (39342064543403239021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39342064543403239021 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (39342064543403239021 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082F02U / q11EdgeS002G010082Y) = N3.frac (39342064543403239021) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082F02AtanArgument = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39342064543403239021 : Int) * 1273685634000000000 = (39342064543403239021 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082F02U / q11EdgeS002G010082Y) = q11EdgeS002G010082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082F02LogK : Int := 5
def q11EdgeS002G010082F02LogDown : Rat := ((823855026795 : Rat) / 1099511627776)
def q11EdgeS002G010082F02LogUp : Rat := ((205963756699 : Rat) / 274877906944)
def q11EdgeS002G010082F02LogY : Rat := ((-275656600981 : Rat) / 1923366654571)
theorem q11EdgeS002G010082F02LogK_exact : logRed q11EdgeS002G010082F02LogArgument = q11EdgeS002G010082F02LogK := by
  have hBridge1 : q11EdgeS002G010082F02LogArgument = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2099946960894398184733328699162428839 : Int) * 1549420317631564291986038866514057038441 + (50351136007120018876300184641777941310 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082F02LogArgument.num = (1549420317631564291986038866514057038441 : Int) ∧ q11EdgeS002G010082F02LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-2099946960894398184733328699162428839) (50351136007120018876300184641777941310) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1549420317631564291986038866514057038441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1549420317631564291986038866514057038441 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1549420317631564291986038866514057038441 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2067846405180349144558768671552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1549420317631564291986038866514057038441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082F02LogArgument / pow2z (5 : Int)) = N3.frac (1549420317631564291986038866514057038441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2067846405180349144558768671552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067846405180349144558768671552799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1549420317631564291986038866514057038441 : Int) * 3 ≤ (4 : Int) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3623124667826703702276958086669028884677 rfl
  have hBridge42 : (q11EdgeS002G010082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2067846405180349144558768671552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067846405180349144558768671552799999999 rfl
  have hInt45 : (2 : Int) * 2067846405180349144558768671552800000000 ≤ (1549420317631564291986038866514057038441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512568142533994586840579256436571115323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G010082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1549420317631564291986038866514057038441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G010082F02LogDown_exact : rdn (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK) = q11EdgeS002G010082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogArgument = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067846405180349144558768671552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1549420317631564291986038866514057038441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK) = N3.frac (1549420317631564291986038866514057038441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067846405180349144558768671552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823855026795 : Int) * 2067846405180349144558768671552800000000 ≤ (1549420317631564291986038866514057038441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487236420846853632934234864697715337216 rfl
  have hInt18 : (1549420317631564291986038866514057038441 : Int) * 1099511627776 < ((823855026795 : Int)+1) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580609984333495511624533806855084662783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK)) = N3.frac (823855026795) 1099511627776 := root129_rdn_cert (823855026795 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F02LogDown = N3.frac (823855026795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823855026795 : Int) * 1099511627776 = (823855026795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK)) = q11EdgeS002G010082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F02LogUp_exact : rup (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK) = q11EdgeS002G010082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G010082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogArgument = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067846405180349144558768671552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1549420317631564291986038866514057038441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (1549420317631564291986038866514057038441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK) = N3.frac (1549420317631564291986038866514057038441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067846405180349144558768671552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823855026796 : Int)-1) * 2067846405180349144558768671552800000000 < (1549420317631564291986038866514057038441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487236420846853632934234864697715337215 rfl
  have hInt18 : (1549420317631564291986038866514057038441 : Int) * 1099511627776 ≤ (823855026796 : Int) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1580609984333495511624533806855084662784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK)) = N3.frac (823855026796) 1099511627776 := root129_rup_cert (823855026796 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F02LogUp = N3.frac (205963756699) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823855026796 : Int) * 274877906944 = (205963756699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082F02LogArgument / pow2z q11EdgeS002G010082F02LogK)) = q11EdgeS002G010082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F02LogY_exact : logCoordinate q11EdgeS002G010082F02LogDown = q11EdgeS002G010082F02LogY := by
  have hBridge1 : q11EdgeS002G010082F02LogDown = N3.frac (823855026795) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823855026795 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275656600981 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082F02LogDown - (1 : Rat)) = N3.frac (-275656600981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823855026795 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923366654571 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082F02LogDown + (1 : Rat)) = N3.frac (1923366654571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275656600981 : Int) * 1099511627776 * (1923366654571 : Int) = (-275656600981 : Int) * 1099511627776 * (1923366654571 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082F02LogDown - (1 : Rat)) / (q11EdgeS002G010082F02LogDown + (1 : Rat))) = N3.frac (-275656600981) (1923366654571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082F02LogDown = ((q11EdgeS002G010082F02LogDown - (1 : Rat)) / (q11EdgeS002G010082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082F02LogDown = N3.frac (-275656600981) (1923366654571) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt23 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275656600981 : Int) * 1923366654571 = (-275656600981 : Int) * 1923366654571 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082F02LogDown = q11EdgeS002G010082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082F02LogH0 : Rat := ((2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628 : Rat) / 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465)
def q11EdgeS002G010082F02LogH1 : Rat := ((219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283 : Rat) / 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865)
def q11EdgeS002G010082F02LogH2 : Rat := ((35606832081170101341368013198270218860944585237225925121314260991240303294048 : Rat) / 175418637471020837004366301832205858128613471516146733161164056889313038841265)
def q11EdgeS002G010082F02LogH3 : Rat := ((1376834470485121377521152071097570543396021924192319 : Rat) / 9483782038811524963963232771417727689858992083408933)
def q11EdgeS002G010082F02LogH4 : Rat := ((41376611222051629038595700 : Rat) / 366234589503648403084210059)
def q11EdgeS002G010082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F02LogP1 : Rat := ((75986561664398250162361 : Rat) / 3699339287915640435194041)
def q11EdgeS002G010082F02LogP2 : Rat := ((5773957553577397769936042879849228562861094321 : Rat) / 13685111167116197639196584085739866796333321909681)
def q11EdgeS002G010082F02LogP3 : Rat := ((438743181692526998975078928644068457616160457179546739652028385051881 : Rat) / 50625869400006013565473680182454793110710958590518537708849655667911410921)
def q11EdgeS002G010082F02LogP4 : Rat := ((33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041 : Rat) / 187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761)
def q11EdgeS002G010082F02LogP5 : Rat := ((2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801 : Rat) / 692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201)
def q11EdgeS002G010082F02LogP6 : Rat := ((192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161 : Rat) / 2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241)
theorem q11EdgeS002G010082F02LogH6_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 6 0 = q11EdgeS002G010082F02LogH6 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082F02LogH5_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 5 1 = q11EdgeS002G010082F02LogH5 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3699339287915640435194041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH6)) = q11EdgeS002G010082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 5 0 q11EdgeS002G010082F02LogH6 q11EdgeS002G010082F02LogH5 q11EdgeS002G010082F02LogH6_exact hBridge32
theorem q11EdgeS002G010082F02LogH4_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 4 2 = q11EdgeS002G010082F02LogH4 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH4 = N3.frac (41376611222051629038595700) (366234589503648403084210059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40692732167072044787134451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (1 : Int) * (40692732167072044787134451 : Int) = (75986561664398250162361 : Int) * 3699339287915640435194041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH5) = N3.frac (75986561664398250162361) (40692732167072044787134451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40692732167072044787134451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366234589503648403084210059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40692732167072044787134451 + (75986561664398250162361 : Int) * 9) * (366234589503648403084210059 : Int) = (41376611222051629038595700 : Int) * 9 * 40692732167072044787134451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH5)) = N3.frac (41376611222051629038595700) (366234589503648403084210059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366234589503648403084210059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366234589503648403084210059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41376611222051629038595700 : Int) * 366234589503648403084210059 = (41376611222051629038595700 : Int) * 366234589503648403084210059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH5)) = q11EdgeS002G010082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 4 1 q11EdgeS002G010082F02LogH5 q11EdgeS002G010082F02LogH4 q11EdgeS002G010082F02LogH5_exact hBridge32
theorem q11EdgeS002G010082F02LogH3_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 3 3 = q11EdgeS002G010082F02LogH3 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH3 = N3.frac (1376834470485121377521152071097570543396021924192319) (9483782038811524963963232771417727689858992083408933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH4 = N3.frac (41376611222051629038595700) (366234589503648403084210059) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366234589503648403084210059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1354826005544503566280461824488246812836998869058419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (41376611222051629038595700 : Int) * (1354826005544503566280461824488246812836998869058419 : Int) = (3144066420088258748670035229903390079860436447700 : Int) * 3699339287915640435194041 * 366234589503648403084210059 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH4) = N3.frac (3144066420088258748670035229903390079860436447700) (1354826005544503566280461824488246812836998869058419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1354826005544503566280461824488246812836998869058419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9483782038811524963963232771417727689858992083408933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1354826005544503566280461824488246812836998869058419 + (3144066420088258748670035229903390079860436447700 : Int) * 7) * (9483782038811524963963232771417727689858992083408933 : Int) = (1376834470485121377521152071097570543396021924192319 : Int) * 7 * 1354826005544503566280461824488246812836998869058419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH4)) = N3.frac (1376834470485121377521152071097570543396021924192319) (9483782038811524963963232771417727689858992083408933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9483782038811524963963232771417727689858992083408933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9483782038811524963963232771417727689858992083408933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1376834470485121377521152071097570543396021924192319 : Int) * 9483782038811524963963232771417727689858992083408933 = (1376834470485121377521152071097570543396021924192319 : Int) * 9483782038811524963963232771417727689858992083408933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH4)) = q11EdgeS002G010082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 3 2 q11EdgeS002G010082F02LogH4 q11EdgeS002G010082F02LogH3 q11EdgeS002G010082F02LogH4_exact hBridge32
theorem q11EdgeS002G010082F02LogH2_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 2 4 = q11EdgeS002G010082F02LogH2 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH2 = N3.frac (35606832081170101341368013198270218860944585237225925121314260991240303294048) (175418637471020837004366301832205858128613471516146733161164056889313038841265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH3 = N3.frac (1376834470485121377521152071097570543396021924192319) (9483782038811524963963232771417727689858992083408933) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9483782038811524963963232771417727689858992083408933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35083727494204167400873260366441171625722694303229346632232811377862607768253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (1376834470485121377521152071097570543396021924192319 : Int) * (35083727494204167400873260366441171625722694303229346632232811377862607768253 : Int) = (104620917393186788098950566365809447044378186799315697816289922675539105159 : Int) * 3699339287915640435194041 * 9483782038811524963963232771417727689858992083408933 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH3) = N3.frac (104620917393186788098950566365809447044378186799315697816289922675539105159) (35083727494204167400873260366441171625722694303229346632232811377862607768253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35083727494204167400873260366441171625722694303229346632232811377862607768253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175418637471020837004366301832205858128613471516146733161164056889313038841265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35083727494204167400873260366441171625722694303229346632232811377862607768253 + (104620917393186788098950566365809447044378186799315697816289922675539105159 : Int) * 5) * (175418637471020837004366301832205858128613471516146733161164056889313038841265 : Int) = (35606832081170101341368013198270218860944585237225925121314260991240303294048 : Int) * 5 * 35083727494204167400873260366441171625722694303229346632232811377862607768253 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH3)) = N3.frac (35606832081170101341368013198270218860944585237225925121314260991240303294048) (175418637471020837004366301832205858128613471516146733161164056889313038841265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175418637471020837004366301832205858128613471516146733161164056889313038841265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175418637471020837004366301832205858128613471516146733161164056889313038841265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35606832081170101341368013198270218860944585237225925121314260991240303294048 : Int) * 175418637471020837004366301832205858128613471516146733161164056889313038841265 = (35606832081170101341368013198270218860944585237225925121314260991240303294048 : Int) * 175418637471020837004366301832205858128613471516146733161164056889313038841265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH3)) = q11EdgeS002G010082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 2 3 q11EdgeS002G010082F02LogH3 q11EdgeS002G010082F02LogH2 q11EdgeS002G010082F02LogH3_exact hBridge32
theorem q11EdgeS002G010082F02LogH1_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 1 5 = q11EdgeS002G010082F02LogH1 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH1 = N3.frac (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283) (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH2 = N3.frac (35606832081170101341368013198270218860944585237225925121314260991240303294048) (175418637471020837004366301832205858128613471516146733161164056889313038841265) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175418637471020837004366301832205858128613471516146733161164056889313038841265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (35606832081170101341368013198270218860944585237225925121314260991240303294048 : Int) * (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) = (2705640741609705785506476505397584478754004672961094013082741801914272903156706855761493499124927328 : Int) * 3699339287915640435194041 * 175418637471020837004366301832205858128613471516146733161164056889313038841265 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH2) = N3.frac (2705640741609705785506476505397584478754004672961094013082741801914272903156706855761493499124927328) (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 + (2705640741609705785506476505397584478754004672961094013082741801914272903156706855761493499124927328 : Int) * 3) * (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) = (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283 : Int) * 3 * 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH2)) = N3.frac (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283) (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283 : Int) * 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 = (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283 : Int) * 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH2)) = q11EdgeS002G010082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 1 4 q11EdgeS002G010082F02LogH2 q11EdgeS002G010082F02LogH1 q11EdgeS002G010082F02LogH2_exact hBridge32
theorem q11EdgeS002G010082F02LogH0_exact : hsum (q11EdgeS002G010082F02LogY ^ 2) 0 6 = q11EdgeS002G010082F02LogH0 := by
  have hBridge1 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt2 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge6 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge8 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F02LogH0 = N3.frac (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628) (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F02LogH1 = N3.frac (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283) (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865) := rfl
  have hInt19 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75986561664398250162361 : Int) * (219016659884669073745835435781742792675045546185425109600695704870221121380713154781328817472482561283 : Int) * (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) = (16642322931856945120780521178379745205737582165369743519008638069531285641453909856111259127118629491105082768592695882469163 : Int) * 3699339287915640435194041 * 648933057429178103880986877829035624588874624537392046762838889204920545432669343776701971920072901865 := rfl
  have hBridge23 : ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH1) = N3.frac (16642322931856945120780521178379745205737582165369743519008638069531285641453909856111259127118629491105082768592695882469163) (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 + (16642322931856945120780521178379745205737582165369743519008638069531285641453909856111259127118629491105082768592695882469163 : Int) * 1) * (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) = (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628 : Int) * 1 * 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH1)) = N3.frac (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628) (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628 : Int) * 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 = (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628 : Int) * 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F02LogY ^ 2) * q11EdgeS002G010082F02LogH1)) = q11EdgeS002G010082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 0 5 q11EdgeS002G010082F02LogH1 q11EdgeS002G010082F02LogH0 q11EdgeS002G010082F02LogH1_exact hBridge32
theorem q11EdgeS002G010082F02LogP0_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F02LogP0 := by
  have hBridge1 : q11EdgeS002G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082F02LogP1_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F02LogP1 := by
  have hBridge1 : q11EdgeS002G010082F02LogP1 = N3.frac (75986561664398250162361) (3699339287915640435194041) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75986561664398250162361 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP0 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75986561664398250162361 : Int) * 3699339287915640435194041 = (75986561664398250162361 : Int) * 3699339287915640435194041 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP0 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 0 q11EdgeS002G010082F02LogP0 q11EdgeS002G010082F02LogP1 q11EdgeS002G010082F02LogP0_exact hBridge19
theorem q11EdgeS002G010082F02LogP2_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F02LogP2 := by
  have hBridge1 : q11EdgeS002G010082F02LogP2 = N3.frac (5773957553577397769936042879849228562861094321) (13685111167116197639196584085739866796333321909681) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP1 = N3.frac (75986561664398250162361) (3699339287915640435194041) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13685111167116197639196584085739866796333321909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75986561664398250162361 : Int) * (75986561664398250162361 : Int) * (13685111167116197639196584085739866796333321909681 : Int) = (5773957553577397769936042879849228562861094321 : Int) * 3699339287915640435194041 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP1 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (5773957553577397769936042879849228562861094321) (13685111167116197639196584085739866796333321909681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13685111167116197639196584085739866796333321909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13685111167116197639196584085739866796333321909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5773957553577397769936042879849228562861094321 : Int) * 13685111167116197639196584085739866796333321909681 = (5773957553577397769936042879849228562861094321 : Int) * 13685111167116197639196584085739866796333321909681 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP1 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 1 q11EdgeS002G010082F02LogP1 q11EdgeS002G010082F02LogP2 q11EdgeS002G010082F02LogP1_exact hBridge19
theorem q11EdgeS002G010082F02LogP3_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F02LogP3 := by
  have hBridge1 : q11EdgeS002G010082F02LogP3 = N3.frac (438743181692526998975078928644068457616160457179546739652028385051881) (50625869400006013565473680182454793110710958590518537708849655667911410921) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP2 = N3.frac (5773957553577397769936042879849228562861094321) (13685111167116197639196584085739866796333321909681) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (13685111167116197639196584085739866796333321909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50625869400006013565473680182454793110710958590518537708849655667911410921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5773957553577397769936042879849228562861094321 : Int) * (75986561664398250162361 : Int) * (50625869400006013565473680182454793110710958590518537708849655667911410921 : Int) = (438743181692526998975078928644068457616160457179546739652028385051881 : Int) * 13685111167116197639196584085739866796333321909681 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP2 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (438743181692526998975078928644068457616160457179546739652028385051881) (50625869400006013565473680182454793110710958590518537708849655667911410921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50625869400006013565473680182454793110710958590518537708849655667911410921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50625869400006013565473680182454793110710958590518537708849655667911410921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438743181692526998975078928644068457616160457179546739652028385051881 : Int) * 50625869400006013565473680182454793110710958590518537708849655667911410921 = (438743181692526998975078928644068457616160457179546739652028385051881 : Int) * 50625869400006013565473680182454793110710958590518537708849655667911410921 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP2 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 2 q11EdgeS002G010082F02LogP2 q11EdgeS002G010082F02LogP3 q11EdgeS002G010082F02LogP2_exact hBridge19
theorem q11EdgeS002G010082F02LogP4_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F02LogP4 := by
  have hBridge1 : q11EdgeS002G010082F02LogP4 = N3.frac (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041) (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP3 = N3.frac (438743181692526998975078928644068457616160457179546739652028385051881) (50625869400006013565473680182454793110710958590518537708849655667911410921) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (50625869400006013565473680182454793110710958590518537708849655667911410921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438743181692526998975078928644068457616160457179546739652028385051881 : Int) * (75986561664398250162361 : Int) * (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 : Int) = (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041 : Int) * 50625869400006013565473680182454793110710958590518537708849655667911410921 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP3 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041) (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041 : Int) * 187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 = (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041 : Int) * 187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP3 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 3 q11EdgeS002G010082F02LogP3 q11EdgeS002G010082F02LogP4 q11EdgeS002G010082F02LogP3_exact hBridge19
theorem q11EdgeS002G010082F02LogP5_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F02LogP5 := by
  have hBridge1 : q11EdgeS002G010082F02LogP5 = N3.frac (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801) (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP4 = N3.frac (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041) (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33338585830513488238948530410801765026413037219217294601228191260617899946679876233658451041 : Int) * (75986561664398250162361 : Int) * (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 : Int) = (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801 : Int) * 187282267656328457108509921451381132637481854123345468041223344647884717296585669199625388721521761 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP4 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801) (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801 : Int) * 692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 = (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801 : Int) * 692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP4 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 4 q11EdgeS002G010082F02LogP4 q11EdgeS002G010082F02LogP5 q11EdgeS002G010082F02LogP4_exact hBridge19
theorem q11EdgeS002G010082F02LogP6_exact : (q11EdgeS002G010082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F02LogP6 := by
  have hBridge1 : q11EdgeS002G010082F02LogP6 = N3.frac (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161) (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241) := rfl
  have hBridge2 : q11EdgeS002G010082F02LogP5 = N3.frac (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801) (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201) := rfl
  have hBridge3 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hInt4 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge8 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge10 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge9.trans hBridge8
  have hInt11 : (692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2533284508014146924072489403301729286059596990341536405557480668884406244960124167415724076294617355524098019467801 : Int) * (75986561664398250162361 : Int) * (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 : Int) = (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161 : Int) * 692820650670988492618572631922394781201745377015418862370516658865953535331878900425477970769830025495907196156918839026201 * 3699339287915640435194041 := rfl
  have hBridge15 : (q11EdgeS002G010082F02LogP5 * (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161) (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161 : Int) * 2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 = (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161 : Int) * 2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 := rfl
  have hBridge19 : (q11EdgeS002G010082F02LogP5 * (q11EdgeS002G010082F02LogY ^ 2)) = q11EdgeS002G010082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02LogY ^ 2) 5 q11EdgeS002G010082F02LogP5 q11EdgeS002G010082F02LogP6 q11EdgeS002G010082F02LogP5_exact hBridge19
def q11EdgeS002G010082F02LogPositive : QI := ⟨((3493268390909 : Rat) / 1099511627776), ((218329274435 : Rat) / 68719476736)⟩
theorem q11EdgeS002G010082F02LogPositive_exact : logPos q11EdgeS002G010082F02LogArgument q11EdgeS002G010082F02LogK = q11EdgeS002G010082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082F02LogArgument q11EdgeS002G010082F02LogK q11EdgeS002G010082F02LogDown q11EdgeS002G010082F02LogUp q11EdgeS002G010082F02LogY q11EdgeS002G010082F02LogH0 q11EdgeS002G010082F02LogP6 q11EdgeS002G010082F02LogPositive
    q11EdgeS002G010082F02LogDown_exact q11EdgeS002G010082F02LogUp_exact q11EdgeS002G010082F02LogY_exact q11EdgeS002G010082F02LogH0_exact q11EdgeS002G010082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02LogDown = N3.frac (823855026795) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082F02LogUp = N3.frac (205963756699) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G010082F02LogY = N3.frac (-275656600981) (1923366654571) := rfl
  have hBridge7 : q11EdgeS002G010082F02LogH0 = N3.frac (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628) (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465) := rfl
  have hBridge8 : q11EdgeS002G010082F02LogP6 = N3.frac (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161) (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823855026795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823855026794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923366654571 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923366654570 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275656600981 : Int) * 1 < (0 : Int) * 1923366654571 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275656600980 rfl
  have hBridge16 : q11EdgeS002G010082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082F02LogY) = N3.frac (275656600981) (1923366654571) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275656600981) (1923366654571))
  have hInt18 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275656600981 : Int) * (2417265877506832072044134690789477662069785313523796101632848861040060285566414299830392427844579667834423517452316473108255628 : Int) * (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) = (-666335295460887631584843481480374859766583568746363045036209541050000214794565980223278981458997131379899203926515691721735638464543571068 : Int) * 1923366654571 * 2400623554574975126923354169611097916864047731358426358113840222970528999924960389974281168717461038343318434683723777225786465 := rfl
  have hBridge22 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0) = N3.frac (-666335295460887631584843481480374859766583568746363045036209541050000214794565980223278981458997131379899203926515691721735638464543571068) (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-666335295460887631584843481480374859766583568746363045036209541050000214794565980223278981458997131379899203926515691721735638464543571068 : Int) * (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) = (-1332670590921775263169686962960749719533167137492726090072419082100000429589131960446557962917994262759798407853031383443471276929087142136 : Int) * 1 * 4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) = N3.frac (-1332670590921775263169686962960749719533167137492726090072419082100000429589131960446557962917994262759798407853031383443471276929087142136) (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4929547676608249580224980353249685011640437156828431847335720544388725422349902020964025438922140282981634468543308130195855913714969660241105073743440052579611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275656600981 : Int) * (192495579481681758397013382068170195237200627983221271616720160965028360239790497936228028834214414375985193307378173645481994287061638161 : Int) * (4929547676608249580224980353249685011640437156828431847335720544388725422349902020964025438922140282981634468543308130195855913714969660241105073743440052579611 : Int) = (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 1923366654571 * 2562978652506465243960597800271618761092102641935915167836903230180392676141767924654409628724109295585285768796587421866057003933817348480918068241 := rfl
  have hBridge32 : ((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) = N3.frac (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941) (4929547676608249580224980353249685011640437156828431847335720544388725422349902020964025438922140282981634468543308130195855913714969660241105073743440052579611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923366654571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275656600981 : Int) * (-275656600981 : Int) * (3699339287915640435194041 : Int) = (75986561664398250162361 : Int) * 1923366654571 * 1923366654571 := rfl
  have hBridge37 : (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) = N3.frac (75986561664398250162361) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082F02LogY ^ 2) = (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogY) := pow_two q11EdgeS002G010082F02LogY
  have hBridge39 : (q11EdgeS002G010082F02LogY ^ 2) = N3.frac (75986561664398250162361) (3699339287915640435194041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3699339287915640435194041 - (75986561664398250162361 : Int) * 1) * (3699339287915640435194041 : Int) = (3623352726251242185031680 : Int) * 1 * 3699339287915640435194041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2)) = N3.frac (3623352726251242185031680) (3699339287915640435194041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4929547676608249580224980353249685011640437156828431847335720544388725422349902020964025438922140282981634468543308130195855913714969660241105073743440052579611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3699339287915640435194041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4828291925417815443607347513125077509333017903219572327213625911220495748099290794159308886420178311354720418644740239088882671833957373015181396328756574945280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3623352726251242185031680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 3699339287915640435194041 * (4828291925417815443607347513125077509333017903219572327213625911220495748099290794159308886420178311354720418644740239088882671833957373015181396328756574945280 : Int) = (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 4929547676608249580224980353249685011640437156828431847335720544388725422349902020964025438922140282981634468543308130195855913714969660241105073743440052579611 * (3623352726251242185031680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))) = N3.frac (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941) (4828291925417815443607347513125077509333017903219572327213625911220495748099290794159308886420178311354720418644740239088882671833957373015181396328756574945280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4828291925417815443607347513125077509333017903219572327213625911220495748099290794159308886420178311354720418644740239088882671833957373015181396328756574945280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * (2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 : Int) = (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 1 * 4828291925417815443607347513125077509333017903219572327213625911220495748099290794159308886420178311354720418644740239088882671833957373015181396328756574945280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2)))) = N3.frac (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941) (2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G010082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G010082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205963756699 : Int) * 1099511627776 - (823855026795 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823855026795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823855026795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823855026795 : Int) = (1 : Int) * 1099511627776 * (823855026795 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) / q11EdgeS002G010082F02LogDown) = N3.frac (1) (823855026795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1332670590921775263169686962960749719533167137492726090072419082100000429589131960446557962917994262759798407853031383443471276929087142136 : Int) * 2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 - (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515) * (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) = (-160957853972633089212078423196412408558963451623658894527363835944892704594997807998193430980264059113391880285106634230015068228757374250949875678531853889997987 : Int) * 4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 * 2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) = N3.frac (-160957853972633089212078423196412408558963451623658894527363835944892704594997807998193430980264059113391880285106634230015068228757374250949875678531853889997987) (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-160957853972633089212078423196412408558963451623658894527363835944892704594997807998193430980264059113391880285106634230015068228757374250949875678531853889997987 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840) * (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Int) = (33793853302069827591554105553429389187508023236118759242284579375305582448506507507404475880525676368302291103072133002952437023249963097602772187882129671010671955815069133353 : Int) * 557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogK : Rat) * L2.lo)) = N3.frac (33793853302069827591554105553429389187508023236118759242284579375305582448506507507404475880525676368302291103072133002952437023249963097602772187882129671010671955815069133353) (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1332670590921775263169686962960749719533167137492726090072419082100000429589131960446557962917994262759798407853031383443471276929087142136 : Int) * 2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 + (53062677143788319273271964042882892049297880155413448833081650179074914593968654768642113728581205424239540540296096895861160252608671561498979635941 : Int) * 4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515) * (111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968 : Int) = (-32191570789623626474329643938432152234230311099376654779112564516801796442453039491155982495430280514157472675821593300079654292573903642848933883423865059638649 : Int) * 4617279295047212351666107821135081112473110568488518633716484071228443070511809375304520700206627056031424333868186175867408592501462181515 * 2414145962708907721803673756562538754666508951609786163606812955610247874049645397079654443210089155677360209322370119544441335916978686507590698164378287472640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) = N3.frac (-32191570789623626474329643938432152234230311099376654779112564516801796442453039491155982495430280514157472675821593300079654292573903642848933883423865059638649) (111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823855026795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32191570789623626474329643938432152234230311099376654779112564516801796442453039491155982495430280514157472675821593300079654292573903642848933883423865059638649 : Int) * 823855026795 + (1 : Int) * 111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968) * (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) = (-160957853947441232068502382061820556483676014471556193530470977270019046356579869326658767534261790404017273270585343283339713347023038876872913183671637081158493 : Int) * 111533543477151536747329727553189290465592713564372120758634758549193451781093617345080035276306118992294041670693499522953189719364415316650690255194276881235968 * 823855026795 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) / q11EdgeS002G010082F02LogDown)) = N3.frac (-160957853947441232068502382061820556483676014471556193530470977270019046356579869326658767534261790404017273270585343283339713347023038876872913183671637081158493) (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-160957853947441232068502382061820556483676014471556193530470977270019046356579869326658767534261790404017273270585343283339713347023038876872913183671637081158493 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840) * (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Int) = (33793853302550324134415364627097309118804766254096138721855591424293599745438419121541448302944835478238082269309562505849369738160502207064571661412790818924714643352831907287 : Int) * 557667717385757683736648637765946452327963567821860603793173792745967258905468086725400176381530594961470208353467497614765948596822076583253451275971384406179840 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) / q11EdgeS002G010082F02LogDown)) + ((q11EdgeS002G010082F02LogK : Rat) * L2.hi)) = N3.frac (33793853302550324134415364627097309118804766254096138721855591424293599745438419121541448302944835478238082269309562505849369738160502207064571661412790818924714643352831907287) (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493268390909 : Int) * 10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 ≤ (33793853302069827591554105553429389187508023236118759242284579375305582448506507507404475880525676368302291103072133002952437023249963097602772187882129671010671955815069133353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4382577527843837348408120883247399542249944175198303183810080675362488637083553265388064928159931088907907443717517617037453349469811454394195983623946754580211642930642812928 rfl
  have hInt115 : (33793853302069827591554105553429389187508023236118759242284579375305582448506507507404475880525676368302291103072133002952437023249963097602772187882129671010671955815069133353 : Int) * 1099511627776 < ((3493268390909 : Int)+1) * 10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254090055350088198937014572188285659928316014275051228138577175779770176878774438572357137222656247851091586461839866154341019213470951139660432620014282219788357069357187071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogK : Rat) * L2.lo))) = N3.frac (3493268390909) 1099511627776 := root129_rdn_cert (3493268390909 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493268390960 : Int)-1) * 10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 < (33793853302550324134415364627097309118804766254096138721855591424293599745438419121541448302944835478238082269309562505849369738160502207064571661412790818924714643352831907287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860734350271076598615890643579141616808277431513778752901139786699217438069329665878470393671644283075481963002640386281537377358273609498439759875677217975508680440086003711 rfl
  have hInt119 : (33793853302550324134415364627097309118804766254096138721855591424293599745438419121541448302944835478238082269309562505849369738160502207064571661412790818924714643352831907287 : Int) * 1099511627776 ≤ (3493268390960 : Int) * 10636667583193925547345135455435685202178260189473354411948657851142258813962327703960422065382587336758999030179357483191794368683282405533856416243961036800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9775933232922848948729244811856543585369982757959575659047518064443041375892998038081951671710943053683517067176717096910256991325008796035416656368283818824491319559913996288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) / q11EdgeS002G010082F02LogDown)) + ((q11EdgeS002G010082F02LogK : Rat) * L2.hi))) = N3.frac (3493268390960) 1099511627776 := root129_rup_cert (3493268390960 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082F02LogPositive.lo = N3.frac (3493268390909) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082F02LogPositive.hi = N3.frac (218329274435) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493268390909 : Int) * 1099511627776 = (3493268390909 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogK : Rat) * L2.lo))) = q11EdgeS002G010082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493268390960 : Int) * 68719476736 = (218329274435 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082F02LogY * q11EdgeS002G010082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F02LogY) * q11EdgeS002G010082F02LogP6) / ((1 : Rat) - (q11EdgeS002G010082F02LogY ^ 2))))) + ((q11EdgeS002G010082F02LogUp - q11EdgeS002G010082F02LogDown) / q11EdgeS002G010082F02LogDown)) + ((q11EdgeS002G010082F02LogK : Rat) * L2.hi))) = q11EdgeS002G010082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082F02LogValue : QI := ⟨((3493268390909 : Rat) / 1099511627776), ((218329274435 : Rat) / 68719476736)⟩
theorem q11EdgeS002G010082F02LogValue_exact : logI q11EdgeS002G010082F02LogArgument = q11EdgeS002G010082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082F02LogArgument q11EdgeS002G010082F02LogK q11EdgeS002G010082F02LogPositive q11EdgeS002G010082F02LogValue q11EdgeS002G010082F02LogK_exact q11EdgeS002G010082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02LogArgument = N3.frac (1549420317631564291986038866514057038441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (1549420317631564291986038866514057038441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549420317631564291986038866514057038440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F02LogPositive.lo = N3.frac (3493268390909) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082F02LogPositive.hi = N3.frac (218329274435) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G010082F02LogValue.lo = N3.frac (3493268390909) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082F02LogValue.hi = N3.frac (218329274435) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3493268390909 : Int) * 1099511627776 = (3493268390909 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082F02LogPositive.lo = q11EdgeS002G010082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218329274435 : Int) * 68719476736 = (218329274435 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G010082F02LogPositive.hi = q11EdgeS002G010082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082F02AtanMagnitude : Rat := ((39342064543403239021 : Rat) / 1273685634000000000)
def q11EdgeS002G010082F02AtanReduced : Rat := ((1273685634000000000 : Rat) / 39342064543403239021)
def q11EdgeS002G010082F02AtanRatio : Rat := ((1273685634000000000 : Rat) / 39342064543403239021)
def q11EdgeS002G010082F02AtanDown : Rat := ((4449538239 : Rat) / 137438953472)
def q11EdgeS002G010082F02AtanUp : Rat := ((35596305913 : Rat) / 1099511627776)
def q11EdgeS002G010082F02AtanIndex : Nat := 0
theorem q11EdgeS002G010082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082F02AtanArgument = q11EdgeS002G010082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082F02AtanArgument = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (39342064543403239021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39342064543403239021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082F02AtanMagnitude = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39342064543403239021 : Int) * 1273685634000000000 = (39342064543403239021 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082F02AtanArgument = q11EdgeS002G010082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082F02AtanMagnitude = q11EdgeS002G010082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G010082F02AtanMagnitude = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (39342064543403239021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38068378909403239020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (39342064543403239021 : Int) = (1273685634000000000 : Int) * 1 * (39342064543403239021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082F02AtanMagnitude) = N3.frac (1273685634000000000) (39342064543403239021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082F02AtanReduced = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hInt14 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 39342064543403239021 = (1273685634000000000 : Int) * 39342064543403239021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082F02AtanMagnitude) = q11EdgeS002G010082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082F02AtanIndex_exact : atIdx q11EdgeS002G010082F02AtanReduced = q11EdgeS002G010082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G010082F02AtanReduced = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (39342064543403239021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39342064543403239020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1273685634000000000 : Int) * 8 < (1 : Int) * 39342064543403239021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29152579471403239020 rfl
  have hBridge13 : q11EdgeS002G010082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082F02AtanIndex]
theorem q11EdgeS002G010082F02AtanRatio_exact : (q11EdgeS002G010082F02AtanReduced - (q11EdgeS002G010082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082F02AtanReduced * ((q11EdgeS002G010082F02AtanIndex : Rat) / 4)) = q11EdgeS002G010082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G010082F02AtanReduced = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 1 - (0 : Int) * 39342064543403239021) * (39342064543403239021 : Int) = (1273685634000000000 : Int) * 39342064543403239021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082F02AtanReduced - ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273685634000000000) (39342064543403239021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 39342064543403239021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082F02AtanReduced * ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082F02AtanReduced * ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1273685634000000000 : Int) * 1 * (39342064543403239021 : Int) = (1273685634000000000 : Int) * 39342064543403239021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F02AtanReduced - ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F02AtanReduced * ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1273685634000000000) (39342064543403239021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082F02AtanRatio = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hInt35 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39342064543403239021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1273685634000000000 : Int) * 39342064543403239021 = (1273685634000000000 : Int) * 39342064543403239021 := rfl
  have hBridge38 : ((q11EdgeS002G010082F02AtanReduced - ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F02AtanReduced * ((q11EdgeS002G010082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082F02AtanDown_exact : rdn q11EdgeS002G010082F02AtanRatio = q11EdgeS002G010082F02AtanDown := by
  have hBridge1 : q11EdgeS002G010082F02AtanRatio = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hInt2 : 0 < (39342064543403239021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35596305912 : Int) * 39342064543403239021 ≤ (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17616272220828607848 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 < ((35596305912 : Int)+1) * 39342064543403239021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21725792322574631172 rfl
  have hBridge5 : (rdn q11EdgeS002G010082F02AtanRatio) = N3.frac (35596305912) 1099511627776 := root129_rdn_cert (35596305912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35596305912 : Int) * 137438953472 = (4449538239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082F02AtanRatio) = q11EdgeS002G010082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082F02AtanUp_exact : rup q11EdgeS002G010082F02AtanRatio = q11EdgeS002G010082F02AtanUp := by
  have hBridge1 : q11EdgeS002G010082F02AtanRatio = N3.frac (1273685634000000000) (39342064543403239021) := rfl
  have hInt2 : 0 < (39342064543403239021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35596305913 : Int)-1) * 39342064543403239021 < (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17616272220828607847 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 ≤ (35596305913 : Int) * 39342064543403239021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21725792322574631173 rfl
  have hBridge5 : (rup q11EdgeS002G010082F02AtanRatio) = N3.frac (35596305913) 1099511627776 := root129_rup_cert (35596305913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F02AtanUp = N3.frac (35596305913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35596305913 : Int) * 1099511627776 = (35596305913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082F02AtanRatio) = q11EdgeS002G010082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082F02AtanH0 : Rat := ((925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G010082F02AtanH1 : Rat := ((48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G010082F02AtanH2 : Rat := ((518590753207964022511946101789932264413826186087525295277030688124253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G010082F02AtanH3 : Rat := ((3921734283351050601482824816889696925748546311 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G010082F02AtanH4 : Rat := ((207605939731401480412535 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G010082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F02AtanP1 : Rat := ((19798390540323221121 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G010082F02AtanP2 : Rat := ((391976267987160007568773662573060496641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G010082F02AtanP3 : Rat := ((7760499236148188544060143151740380503357016534265120754561 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G010082F02AtanP4 : Rat := ((153645394665141879371484172589793011254589993281879751746478871494429572282881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G010082F02AtanP5 : Rat := ((3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G010082F02AtanP6 : Rat := ((60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G010082F02AtanH6_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 6 0 = q11EdgeS002G010082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082F02AtanH5_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 5 1 = q11EdgeS002G010082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19798390540323221121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH6)) = q11EdgeS002G010082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 5 0 q11EdgeS002G010082F02AtanH6 q11EdgeS002G010082F02AtanH5 q11EdgeS002G010082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67530caba022a480 : q11EdgeS002G010082F02AtanH4 = N3.frac (207605939731401480412535) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanH4_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 4 2 = q11EdgeS002G010082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH4 = N3.frac (207605939731401480412535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67530caba022a480
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19798390540323221121 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-19798390540323221121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH5) = N3.frac (-19798390540323221121) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-19798390540323221121 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207605939731401480412535 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH5)) = N3.frac (207605939731401480412535) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207605939731401480412535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207605939731401480412535 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH5)) = q11EdgeS002G010082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 4 1 q11EdgeS002G010082F02AtanH5 q11EdgeS002G010082F02AtanH4 q11EdgeS002G010082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d31ed2e68e74dff2 : q11EdgeS002G010082F02AtanH3 = N3.frac (3921734283351050601482824816889696925748546311) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanH3_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 3 3 = q11EdgeS002G010082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH3 = N3.frac (3921734283351050601482824816889696925748546311) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d31ed2e68e74dff2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH4 = N3.frac (207605939731401480412535) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67530caba022a480
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19798390540323221121 : Int) * (207605939731401480412535 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-456695941477010203923085585202099900572415 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH4) = N3.frac (-456695941477010203923085585202099900572415) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-456695941477010203923085585202099900572415 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3921734283351050601482824816889696925748546311 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH4)) = N3.frac (3921734283351050601482824816889696925748546311) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3921734283351050601482824816889696925748546311 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3921734283351050601482824816889696925748546311 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH4)) = q11EdgeS002G010082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 3 2 q11EdgeS002G010082F02AtanH4 q11EdgeS002G010082F02AtanH3 q11EdgeS002G010082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f10f9d15e2cd4af : q11EdgeS002G010082F02AtanH2 = N3.frac (518590753207964022511946101789932264413826186087525295277030688124253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanH2_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 2 4 = q11EdgeS002G010082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH2 = N3.frac (518590753207964022511946101789932264413826186087525295277030688124253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f10f9d15e2cd4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH3 = N3.frac (3921734283351050601482824816889696925748546311) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d31ed2e68e74dff2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-19798390540323221121 : Int) * (3921734283351050601482824816889696925748546311 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-77644026937158707078787727039125210737768809276144996842761834631 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH3) = N3.frac (-77644026937158707078787727039125210737768809276144996842761834631) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-77644026937158707078787727039125210737768809276144996842761834631 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518590753207964022511946101789932264413826186087525295277030688124253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH3)) = N3.frac (518590753207964022511946101789932264413826186087525295277030688124253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518590753207964022511946101789932264413826186087525295277030688124253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518590753207964022511946101789932264413826186087525295277030688124253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH3)) = q11EdgeS002G010082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 2 3 q11EdgeS002G010082F02AtanH3 q11EdgeS002G010082F02AtanH2 q11EdgeS002G010082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4654849bbffb3ab7 : q11EdgeS002G010082F02AtanH1 = N3.frac (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanH1_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 1 5 = q11EdgeS002G010082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH1 = N3.frac (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4654849bbffb3ab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH2 = N3.frac (518590753207964022511946101789932264413826186087525295277030688124253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7f10f9d15e2cd4af
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19798390540323221121 : Int) * (518590753207964022511946101789932264413826186087525295277030688124253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-10267262262611649040552973216151652465923597020857445725789835585104198804333542441947613 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH2) = N3.frac (-10267262262611649040552973216151652465923597020857445725789835585104198804333542441947613) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-10267262262611649040552973216151652465923597020857445725789835585104198804333542441947613 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH2)) = N3.frac (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH2)) = q11EdgeS002G010082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 1 4 q11EdgeS002G010082F02AtanH2 q11EdgeS002G010082F02AtanH1 q11EdgeS002G010082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91891677db6fc086 : q11EdgeS002G010082F02AtanH0 = N3.frac (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanH0_exact : hsum (-q11EdgeS002G010082F02AtanDown ^ 2) 0 6 = q11EdgeS002G010082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge8 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (-19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F02AtanH0 = N3.frac (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91891677db6fc086
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F02AtanH1 = N3.frac (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4654849bbffb3ab7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19798390540323221121 : Int) * (48985376393760736503712815457702207042903187431524018693754760055834487429142288865212156521 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-323277204202801662963046254364350940976546825208237764275102567543341252322404152600090491144628467491181693347 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH1) = N3.frac (-323277204202801662963046254364350940976546825208237764275102567543341252322404152600090491144628467491181693347) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-323277204202801662963046254364350940976546825208237764275102567543341252322404152600090491144628467491181693347 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH1)) = N3.frac (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F02AtanDown ^ 2)) * q11EdgeS002G010082F02AtanH1)) = q11EdgeS002G010082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F02AtanDown ^ 2) 0 5 q11EdgeS002G010082F02AtanH1 q11EdgeS002G010082F02AtanH0 q11EdgeS002G010082F02AtanH1_exact hBridge33
theorem q11EdgeS002G010082F02AtanP0_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1fbd3b45f1591d56 : q11EdgeS002G010082F02AtanP1 = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP1_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP1 = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fbd3b45f1591d56
  have hBridge2 : q11EdgeS002G010082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP0 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19798390540323221121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (19798390540323221121 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP0 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 0 q11EdgeS002G010082F02AtanP0 q11EdgeS002G010082F02AtanP1 q11EdgeS002G010082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e87bfb11d38b381 : q11EdgeS002G010082F02AtanP2 = N3.frac (391976267987160007568773662573060496641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP2_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP2 = N3.frac (391976267987160007568773662573060496641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e87bfb11d38b381
  have hBridge2 : q11EdgeS002G010082F02AtanP1 = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fbd3b45f1591d56
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19798390540323221121 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (391976267987160007568773662573060496641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP1 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (391976267987160007568773662573060496641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391976267987160007568773662573060496641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (391976267987160007568773662573060496641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP1 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 1 q11EdgeS002G010082F02AtanP1 q11EdgeS002G010082F02AtanP2 q11EdgeS002G010082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc9202eba2f435fd : q11EdgeS002G010082F02AtanP3 = N3.frac (7760499236148188544060143151740380503357016534265120754561) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP3_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP3 = N3.frac (7760499236148188544060143151740380503357016534265120754561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc9202eba2f435fd
  have hBridge2 : q11EdgeS002G010082F02AtanP2 = N3.frac (391976267987160007568773662573060496641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e87bfb11d38b381
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391976267987160007568773662573060496641 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (7760499236148188544060143151740380503357016534265120754561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP2 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (7760499236148188544060143151740380503357016534265120754561) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7760499236148188544060143151740380503357016534265120754561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (7760499236148188544060143151740380503357016534265120754561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP2 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 2 q11EdgeS002G010082F02AtanP2 q11EdgeS002G010082F02AtanP3 q11EdgeS002G010082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25b63a06f732c660 : q11EdgeS002G010082F02AtanP4 = N3.frac (153645394665141879371484172589793011254589993281879751746478871494429572282881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP4_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP4 = N3.frac (153645394665141879371484172589793011254589993281879751746478871494429572282881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_25b63a06f732c660
  have hBridge2 : q11EdgeS002G010082F02AtanP3 = N3.frac (7760499236148188544060143151740380503357016534265120754561) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bc9202eba2f435fd
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7760499236148188544060143151740380503357016534265120754561 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (153645394665141879371484172589793011254589993281879751746478871494429572282881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP3 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (153645394665141879371484172589793011254589993281879751746478871494429572282881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153645394665141879371484172589793011254589993281879751746478871494429572282881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (153645394665141879371484172589793011254589993281879751746478871494429572282881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP3 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 3 q11EdgeS002G010082F02AtanP3 q11EdgeS002G010082F02AtanP4 q11EdgeS002G010082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_59a1af982d086f3b : q11EdgeS002G010082F02AtanP5 = N3.frac (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP5_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP5 = N3.frac (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_59a1af982d086f3b
  have hBridge2 : q11EdgeS002G010082F02AtanP4 = N3.frac (153645394665141879371484172589793011254589993281879751746478871494429572282881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_25b63a06f732c660
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153645394665141879371484172589793011254589993281879751746478871494429572282881 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP4 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP4 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 4 q11EdgeS002G010082F02AtanP4 q11EdgeS002G010082F02AtanP5 q11EdgeS002G010082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_929744414946d7bf : q11EdgeS002G010082F02AtanP6 = N3.frac (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanP6_exact : (q11EdgeS002G010082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G010082F02AtanP6 = N3.frac (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_929744414946d7bf
  have hBridge2 : q11EdgeS002G010082F02AtanP5 = N3.frac (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_59a1af982d086f3b
  have hBridge3 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4449538239 : Int) * (4449538239 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19798390540323221121 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F02AtanDown ^ 2) = (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanDown) := pow_two q11EdgeS002G010082F02AtanDown
  have hBridge10 : (q11EdgeS002G010082F02AtanDown ^ 2) = N3.frac (19798390540323221121) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3041931528302572889006367966235983144279218424826305824418987410051888715228881865954563325929601 : Int) * (19798390540323221121 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F02AtanP5 * (q11EdgeS002G010082F02AtanDown ^ 2)) = N3.frac (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F02AtanP5 * (q11EdgeS002G010082F02AtanDown ^ 2)) = q11EdgeS002G010082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F02AtanDown ^ 2) 5 q11EdgeS002G010082F02AtanP5 q11EdgeS002G010082F02AtanP6 q11EdgeS002G010082F02AtanP5_exact hBridge19
def q11EdgeS002G010082F02AtanSeries : QI := ⟨((1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Rat) / (5005 * 2 ^ 481)), ((1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G010082F02AtanShifted : QI := ⟨((1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Rat) / (5005 * 2 ^ 481)), ((1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G010082F02AtanPositive : QI := ⟨((916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Rat) / (95462799072265625 * 2 ^ 481)), ((916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G010082F02AtanValue : QI := ⟨((1691524948827 : Rat) / 1099511627776), ((1691524948829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_16274d7d1be2db44 : q11EdgeS002G010082F02AtanSeries.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5688ce27586de466 : q11EdgeS002G010082F02AtanSeries.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanSeries_exact : atser q11EdgeS002G010082F02AtanRatio = q11EdgeS002G010082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082F02AtanRatio q11EdgeS002G010082F02AtanDown q11EdgeS002G010082F02AtanUp q11EdgeS002G010082F02AtanH0 q11EdgeS002G010082F02AtanP6 q11EdgeS002G010082F02AtanSeries
    q11EdgeS002G010082F02AtanDown_exact q11EdgeS002G010082F02AtanUp_exact q11EdgeS002G010082F02AtanH0_exact q11EdgeS002G010082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02AtanDown = N3.frac (4449538239) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G010082F02AtanUp = N3.frac (35596305913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082F02AtanH0 = N3.frac (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91891677db6fc086
  have hBridge7 : q11EdgeS002G010082F02AtanP6 = N3.frac (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_929744414946d7bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4449538239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4449538239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4449538239 : Int) * (925566150628553210100185784223863878731612541256407788063367290049314744808860828598528602632066585015818863244893 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (4118341979945781393586977667908285264747168820452351556765360512176230152773553002878377796546616317622030451905663024963427 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) = N3.frac (4118341979945781393586977667908285264747168820452351556765360512176230152773553002878377796546616317622030451905663024963427) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4449538239 : Int) * (60225348394256617861947346378854374921482417803105868093599994134407948733082106808395903590205954837646994002302721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) = N3.frac (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat)) = N3.frac (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4118341979945781393586977667908285264747168820452351556765360512176230152773553002878377796546616317622030451905663024963427 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) - ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat))) = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4118341979945781393586977667908285264747168820452351556765360512176230152773553002878377796546616317622030451905663024963427 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (267974990637342069155545140717290722225578640581093933047763205071223873513400438570639819275578781935617336596649611143248319 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1011312646816730472426242966046254282264870027705618241026019458632169407344701107291735466278624660612759938500888694700117383636106461602124404799 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) + ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat))) = N3.frac (1011312646816730472426242966046254282264870027705618241026019458632169407344701107291735466278624660612759938500888694700117383636106461602124404799) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35596305913 : Int) * 137438953472 - (4449538239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G010082F02AtanUp - q11EdgeS002G010082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1011312646816730472426242966046254282264870027705618241026019458632169407344701107291735466278624660612759938500888694700117383636106461602124404799 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) + ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F02AtanUp - q11EdgeS002G010082F02AtanDown)) = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082F02AtanSeries.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16274d7d1be2db44
  have hBridge52 : q11EdgeS002G010082F02AtanSeries.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5688ce27586de466
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) - ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat))) = q11EdgeS002G010082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanH0) + ((q11EdgeS002G010082F02AtanDown * q11EdgeS002G010082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F02AtanUp - q11EdgeS002G010082F02AtanDown)) = q11EdgeS002G010082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cf914b38cd6e1b4d : q11EdgeS002G010082F02AtanShifted.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cb02caf6c6bdef2 : q11EdgeS002G010082F02AtanShifted.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanShifted_exact : atanS q11EdgeS002G010082F02AtanReduced = q11EdgeS002G010082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082F02AtanReduced q11EdgeS002G010082F02AtanRatio q11EdgeS002G010082F02AtanIndex q11EdgeS002G010082F02AtanSeries q11EdgeS002G010082F02AtanShifted
    q11EdgeS002G010082F02AtanIndex_exact q11EdgeS002G010082F02AtanRatio_exact q11EdgeS002G010082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02AtanSeries.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16274d7d1be2db44
  have hBridge5 : q11EdgeS002G010082F02AtanSeries.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5688ce27586de466
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082F02AtanSeries.lo) = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082F02AtanSeries.hi) = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082F02AtanShifted.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf914b38cd6e1b4d
  have hBridge17 : q11EdgeS002G010082F02AtanShifted.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3cb02caf6c6bdef2
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082F02AtanSeries.lo) = q11EdgeS002G010082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082F02AtanSeries.hi) = q11EdgeS002G010082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a512c6c658fbc254 : q11EdgeS002G010082F02AtanPositive.lo = N3.frac (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c309d423d6d55b7 : q11EdgeS002G010082F02AtanPositive.hi = N3.frac (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F02AtanPositive_exact : atanP q11EdgeS002G010082F02AtanMagnitude = q11EdgeS002G010082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082F02AtanMagnitude q11EdgeS002G010082F02AtanReduced q11EdgeS002G010082F02AtanShifted q11EdgeS002G010082F02AtanPositive
    q11EdgeS002G010082F02AtanReduced_exact q11EdgeS002G010082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02AtanMagnitude = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (39342064543403239021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38068378909403239020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082F02AtanShifted.lo = N3.frac (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf914b38cd6e1b4d
  have hBridge24 : q11EdgeS002G010082F02AtanShifted.hi = N3.frac (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3cb02caf6c6bdef2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1011312646845151002231707907352499326471740830005930545793519668723644863961100323205857002264933927869184834169885697986362400984210685673618282559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F02AtanShifted.hi) = N3.frac (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1011312646816730472219902223255500889015100269353304384912323905384727078897923439386893083673306322913367277658693032609692034456686261021823199169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F02AtanShifted.lo) = N3.frac (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082F02AtanPositive.lo = N3.frac (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a512c6c658fbc254
  have hBridge46 : q11EdgeS002G010082F02AtanPositive.hi = N3.frac (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c309d423d6d55b7
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F02AtanShifted.hi) = q11EdgeS002G010082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F02AtanShifted.lo) = q11EdgeS002G010082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082F02AtanValue_exact : atanI q11EdgeS002G010082F02AtanArgument = q11EdgeS002G010082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082F02AtanArgument q11EdgeS002G010082F02AtanMagnitude q11EdgeS002G010082F02AtanPositive q11EdgeS002G010082F02AtanValue
    q11EdgeS002G010082F02AtanMagnitude_exact q11EdgeS002G010082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02AtanArgument = N3.frac (39342064543403239021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (39342064543403239021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39342064543403239021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F02AtanPositive.lo = N3.frac (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a512c6c658fbc254
  have hBridge10 : q11EdgeS002G010082F02AtanPositive.hi = N3.frac (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c309d423d6d55b7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691524948827 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 549736502028971354747700871261193013873832088001795738212660527219116215383302044921358275087297642860123958715808639486211636877961887309958548599329765873156096 rfl
  have hInt13 : (916939453599005252592611485551702127314150791113933930533033011896882294628364455314656630123530398132241743567215282175188001404573120195939990907894197288077821 : Int) * 1099511627776 < ((1691524948827 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46285207196932771155043198224082153983213417675930267724918840720832269144016029446246249366162185160160075641744466729903060321853400011436651400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G010082F02AtanPositive.lo) = N3.frac (1691524948827) 1099511627776 := root129_rdn_cert (1691524948827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691524948829 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 549736509632914367502879484749807383078975919136142995141570121360057672867292098777523129955018179983677191466443229121093592831986701006047427045711621990121471 rfl
  have hInt17 : (916939453599547331186209836058299910376843233092460506279262433519717446132188263787255922385027073132295890848280659191889121865658455472118584630671533002028547 : Int) * 1099511627776 ≤ (1691524948829 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46285199592989758399864584735467784778069586541583010796009246579890811660025975590081394498441648036606842891109877095021104367828586315347772954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G010082F02AtanPositive.hi) = N3.frac (1691524948829) 1099511627776 := root129_rup_cert (1691524948829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082F02AtanValue.lo = N3.frac (1691524948827) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082F02AtanValue.hi = N3.frac (1691524948829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691524948827 : Int) * 1099511627776 = (1691524948827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082F02AtanPositive.lo) = q11EdgeS002G010082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691524948829 : Int) * 1099511627776 = (1691524948829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082F02AtanPositive.hi) = q11EdgeS002G010082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082F02 : EV := ⟨⟨((1717548555987 : Rat) / 549755813888), ((858774278025 : Rat) / 274877906944)⟩, ⟨((3493268390909 : Rat) / 2199023255552), ((218329274435 : Rat) / 137438953472)⟩, ⟨((1691524948827 : Rat) / 1099511627776), ((1691524948829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082F02AtU_exact : edge q11EdgeS002G010082F02U q11EdgeS002G010082Y = q11EdgeS002G010082F02 := by
  refine q11Edge082_exact q11EdgeS002G010082F02U q11EdgeS002G010082Y q11EdgeS002G010082F02LogArgument q11EdgeS002G010082F02AtanArgument q11EdgeS002G010082F02LogValue q11EdgeS002G010082F02AtanValue q11EdgeS002G010082F02
    q11EdgeS002G010082F02LogArgument_exact q11EdgeS002G010082F02AtanArgument_exact q11EdgeS002G010082F02LogValue_exact q11EdgeS002G010082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F02U = N3.frac (39342064543403239021) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (39342064543403239021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39342064543403239021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082F02LogValue.lo = N3.frac (3493268390909) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082F02LogValue.hi = N3.frac (218329274435) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3493268390909 : Int) * (2199023255552 : Int) = (3493268390909 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) = N3.frac (3493268390909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (218329274435 : Int) * (137438953472 : Int) = (218329274435 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) = N3.frac (218329274435) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082F02AtanValue.lo = N3.frac (1691524948827) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082F02AtanValue.hi = N3.frac (1691524948829) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3493268390909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1294245135357 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) - (1 : Rat)) = N3.frac (1294245135357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39342064543403239021 : Int) * (1294245135357 : Int) * (17677220193726084550796247040000 : Int) = (50918275650200755488166369165497 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) - (1 : Rat))) = N3.frac (50918275650200755488166369165497) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1691524948827 : Int) * (13810328276348503555309568 : Int) = (3366360979489898517684375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.lo) = N3.frac (3366360979489898517684375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50918275650200755488166369165497 : Int) * 13810328276348503555309568 + (3366360979489898517684375 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (55227217703947825590802369165497 : Int) * 17677220193726084550796247040000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.lo)) = N3.frac (55227217703947825590802369165497) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((218329274435 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (80890320963 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) - (1 : Rat)) = N3.frac (80890320963) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39342064543403239021 : Int) * (80890320963 : Int) * (1104826262107880284424765440000 : Int) = (3182392228262950048742495897223 : Int) * 8038669054133645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) - (1 : Rat))) = N3.frac (3182392228262950048742495897223) (1104826262107880284424765440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1691524948829 : Int) * (13810328276348503555309568 : Int) = (3366360979493878785290625 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.hi) = N3.frac (3366360979493878785290625) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1104826262107880284424765440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3182392228262950048742495897223 : Int) * 13810328276348503555309568 + (3366360979493878785290625 : Int) * 1104826262107880284424765440000) * (1104826262107880284424765440000 : Int) = (3451701106622460351565745897223 : Int) * 1104826262107880284424765440000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.hi)) = N3.frac (3451701106622460351565745897223) (1104826262107880284424765440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3435097111974 : Int) * 17677220193726084550796247040000 ≤ (55227217703947825590802369165497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10253142247734505851031149084672 rfl
  have hInt80 : (55227217703947825590802369165497 : Int) * 1099511627776 < ((3435097111974 : Int)+1) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7424077945991578699765097955327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.lo))) = N3.frac (3435097111974) 1099511627776 := root129_rdn_cert (3435097111974 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1104826262107880284424765440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3435097112100 : Int)-1) * 1104826262107880284424765440000 < (3451701106622460351565745897223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769517214144009359793269506047 rfl
  have hInt84 : (3451701106622460351565745897223 : Int) * 1099511627776 ≤ (3435097112100 : Int) * 1104826262107880284424765440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335309047963870924631495933952 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.hi))) = N3.frac (3435097112100) 1099511627776 := root129_rup_cert (3435097112100 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082F02.g.lo = N3.frac (1717548555987) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3435097111974 : Int) * 549755813888 = (1717548555987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.lo))) = q11EdgeS002G010082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082F02.g.hi = N3.frac (858774278025) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3435097112100 : Int) * 274877906944 = (858774278025 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F02AtanValue.hi))) = q11EdgeS002G010082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082F02.l.lo = N3.frac (3493268390909) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3493268390909 : Int) * 2199023255552 = (3493268390909 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.lo) = q11EdgeS002G010082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082F02.l.hi = N3.frac (218329274435) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (218329274435 : Int) * 137438953472 = (218329274435 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F02LogValue.hi) = q11EdgeS002G010082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082F02.a.lo = N3.frac (1691524948827) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691524948827 : Int) * 1099511627776 = (1691524948827 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082F02AtanValue.lo = q11EdgeS002G010082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082F02.a.hi = N3.frac (1691524948829) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691524948829 : Int) * 1099511627776 = (1691524948829 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082F02AtanValue.hi = q11EdgeS002G010082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082F02_exact : edge (q11EdgeS002G010082X + frequencyEdge 2) q11EdgeS002G010082Y = q11EdgeS002G010082F02 := by
  rw [q11EdgeS002G010082F02U_exact]
  exact q11EdgeS002G010082F02AtU_exact

end Li2Lean.P0.Q11Data
end
