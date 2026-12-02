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
def q11EdgeS002G010082E0U : Rat := ((19245391908069126521 : Rat) / 8038669054133645000)
def q11EdgeS002G010082E0LogArgument : Rat := ((372007384789430596395767962611905563441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082E0AtanArgument : Rat := ((19245391908069126521 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082E0U_exact : q11EdgeS002G010082X = q11EdgeS002G010082E0U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082E0U = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19245391908069126521 : Int) * 8038669054133645000 = (19245391908069126521 : Int) * 8038669054133645000 := rfl
  have hBridge6 : q11EdgeS002G010082X = q11EdgeS002G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G010082E0LogArgument_exact : q11EdgeS002G010082E0U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082E0LogArgument := by
  have hBridge1 : q11EdgeS002G010082E0U = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19245391908069126521 : Int) * (19245391908069126521 : Int) * (64620200161885910767461520986025000000 : Int) = (370385109695172614439767962611905563441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082E0U * q11EdgeS002G010082E0U) = N3.frac (370385109695172614439767962611905563441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0U ^ 2) = (q11EdgeS002G010082E0U * q11EdgeS002G010082E0U) := pow_two q11EdgeS002G010082E0U
  have hBridge8 : (q11EdgeS002G010082E0U ^ 2) = N3.frac (370385109695172614439767962611905563441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((370385109695172614439767962611905563441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082E0U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082E0LogArgument = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 = (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082E0U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082E0AtanArgument_exact : q11EdgeS002G010082E0U / q11EdgeS002G010082Y = q11EdgeS002G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G010082E0U = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19245391908069126521 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (19245391908069126521 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082E0U / q11EdgeS002G010082Y) = N3.frac (19245391908069126521) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082E0AtanArgument = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19245391908069126521 : Int) * 1273685634000000000 = (19245391908069126521 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082E0U / q11EdgeS002G010082Y) = q11EdgeS002G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082E0LogK : Int := 3
def q11EdgeS002G010082E0LogDown : Rat := ((395606215403 : Rat) / 549755813888)
def q11EdgeS002G010082E0LogUp : Rat := ((791212430807 : Rat) / 1099511627776)
def q11EdgeS002G010082E0LogY : Rat := ((-154149598485 : Rat) / 945362029291)
theorem q11EdgeS002G010082E0LogK_exact : logRed q11EdgeS002G010082E0LogArgument = q11EdgeS002G010082E0LogK := by
  have hBridge1 : q11EdgeS002G010082E0LogArgument = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-21553822350896110756135489057553953839 : Int) * 372007384789430596395767962611905563441 + (124081650395476461964511350518855472264 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082E0LogArgument.num = (372007384789430596395767962611905563441 : Int) ∧ q11EdgeS002G010082E0LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-21553822350896110756135489057553953839) (124081650395476461964511350518855472264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 372007384789430596395767962611905563441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (372007384789430596395767962611905563441 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 372007384789430596395767962611905563441 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (516961601295087286139692167888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372007384789430596395767962611905563441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082E0LogArgument / pow2z (3 : Int)) = N3.frac (372007384789430596395767962611905563441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (516961601295087286139692167888200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516961601295087286139692167888199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (372007384789430596395767962611905563441 : Int) * 3 ≤ (4 : Int) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951824250812057355371464783717083309677 rfl
  have hBridge42 : (q11EdgeS002G010082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (516961601295087286139692167888200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516961601295087286139692167888199999999 rfl
  have hInt45 : (2 : Int) * 516961601295087286139692167888200000000 ≤ (372007384789430596395767962611905563441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82098951778117216907919552059316690323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 372007384789430596395767962611905563441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G010082E0LogDown_exact : rdn (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK) = q11EdgeS002G010082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogArgument = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516961601295087286139692167888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372007384789430596395767962611905563441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK) = N3.frac (372007384789430596395767962611905563441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (516961601295087286139692167888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791212430806 : Int) * 516961601295087286139692167888200000000 ≤ (372007384789430596395767962611905563441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 471408670757799053624816972315145737216 rfl
  have hInt18 : (372007384789430596395767962611905563441 : Int) * 1099511627776 < ((791212430806 : Int)+1) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45552930537288232514875195573054262783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK)) = N3.frac (791212430806) 1099511627776 := root129_rdn_cert (791212430806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082E0LogDown = N3.frac (395606215403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791212430806 : Int) * 549755813888 = (395606215403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK)) = q11EdgeS002G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082E0LogUp_exact : rup (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK) = q11EdgeS002G010082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogArgument = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516961601295087286139692167888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372007384789430596395767962611905563441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (372007384789430596395767962611905563441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK) = N3.frac (372007384789430596395767962611905563441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (516961601295087286139692167888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791212430807 : Int)-1) * 516961601295087286139692167888200000000 < (372007384789430596395767962611905563441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471408670757799053624816972315145737215 rfl
  have hInt18 : (372007384789430596395767962611905563441 : Int) * 1099511627776 ≤ (791212430807 : Int) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45552930537288232514875195573054262784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK)) = N3.frac (791212430807) 1099511627776 := root129_rup_cert (791212430807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082E0LogUp = N3.frac (791212430807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791212430807 : Int) * 1099511627776 = (791212430807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082E0LogArgument / pow2z q11EdgeS002G010082E0LogK)) = q11EdgeS002G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082E0LogY_exact : logCoordinate q11EdgeS002G010082E0LogDown = q11EdgeS002G010082E0LogY := by
  have hBridge1 : q11EdgeS002G010082E0LogDown = N3.frac (395606215403) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395606215403 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154149598485 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082E0LogDown - (1 : Rat)) = N3.frac (-154149598485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395606215403 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945362029291 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082E0LogDown + (1 : Rat)) = N3.frac (945362029291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154149598485 : Int) * 549755813888 * (945362029291 : Int) = (-154149598485 : Int) * 549755813888 * (945362029291 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082E0LogDown - (1 : Rat)) / (q11EdgeS002G010082E0LogDown + (1 : Rat))) = N3.frac (-154149598485) (945362029291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082E0LogDown = ((q11EdgeS002G010082E0LogDown - (1 : Rat)) / (q11EdgeS002G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082E0LogDown = N3.frac (-154149598485) (945362029291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt23 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154149598485 : Int) * 945362029291 = (-154149598485 : Int) * 945362029291 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082E0LogDown = q11EdgeS002G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082E0LogH0 : Rat := ((44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652 : Rat) / 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877)
def q11EdgeS002G010082E0LogH1 : Rat := ((49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637 : Rat) / 147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951)
def q11EdgeS002G010082E0LogH2 : Rat := ((56030078433302024704816048169060334071307081930948109081675292857548782432 : Rat) / 274820837087303648572726273637387789199988759433489192748023269431150887785)
def q11EdgeS002G010082E0LogH3 : Rat := ((8971522496489388218449674718363794736607303985671 : Rat) / 61501165235981856576363866080433035979342946497597)
def q11EdgeS002G010082E0LogH4 : Rat := ((10044661919094953390246516 : Rat) / 88477227276094556654305419)
def q11EdgeS002G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082E0LogP1 : Rat := ((23762098713086714295225 : Rat) / 893709366425197541962681)
def q11EdgeS002G010082E0LogP2 : Rat := ((564637335250477283654936868459846368457800625 : Rat) / 798716431636128007485245014031597869861596707761)
def q11EdgeS002G010082E0LogP3 : Rat := ((13416968097316077923156678484622975946749192135175689476350439515625 : Rat) / 713820356070918567721366944512695556363607167359712188955904595925067241)
def q11EdgeS002G010082E0LogP4 : Rat := ((318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625 : Rat) / 637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121)
def q11EdgeS002G010082E0LogP5 : Rat := ((7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625 : Rat) / 570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401)
def q11EdgeS002G010082E0LogP6 : Rat := ((180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625 : Rat) / 509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081)
theorem q11EdgeS002G010082E0LogH6_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 6 0 = q11EdgeS002G010082E0LogH6 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082E0LogH5_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 5 1 = q11EdgeS002G010082E0LogH5 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 893709366425197541962681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH6)) = q11EdgeS002G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 5 0 q11EdgeS002G010082E0LogH6 q11EdgeS002G010082E0LogH5 q11EdgeS002G010082E0LogH6_exact hBridge32
theorem q11EdgeS002G010082E0LogH4_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 4 2 = q11EdgeS002G010082E0LogH4 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH4 = N3.frac (10044661919094953390246516) (88477227276094556654305419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9830803030677172961589491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (1 : Int) * (9830803030677172961589491 : Int) = (23762098713086714295225 : Int) * 893709366425197541962681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH5) = N3.frac (23762098713086714295225) (9830803030677172961589491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9830803030677172961589491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88477227276094556654305419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9830803030677172961589491 + (23762098713086714295225 : Int) * 9) * (88477227276094556654305419 : Int) = (10044661919094953390246516 : Int) * 9 * 9830803030677172961589491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH5)) = N3.frac (10044661919094953390246516) (88477227276094556654305419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88477227276094556654305419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88477227276094556654305419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10044661919094953390246516 : Int) * 88477227276094556654305419 = (10044661919094953390246516 : Int) * 88477227276094556654305419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH5)) = q11EdgeS002G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 4 1 q11EdgeS002G010082E0LogH5 q11EdgeS002G010082E0LogH4 q11EdgeS002G010082E0LogH5_exact hBridge32
theorem q11EdgeS002G010082E0LogH3_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 3 3 = q11EdgeS002G010082E0LogH3 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH3 = N3.frac (8971522496489388218449674718363794736607303985671) (61501165235981856576363866080433035979342946497597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH4 = N3.frac (10044661919094953390246516) (88477227276094556654305419) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88477227276094556654305419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8785880747997408082337695154347576568477563785371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (10044661919094953390246516 : Int) * (8785880747997408082337695154347576568477563785371 : Int) = (26520249784568590873139937716602595447105742900 : Int) * 893709366425197541962681 * 88477227276094556654305419 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH4) = N3.frac (26520249784568590873139937716602595447105742900) (8785880747997408082337695154347576568477563785371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8785880747997408082337695154347576568477563785371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61501165235981856576363866080433035979342946497597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8785880747997408082337695154347576568477563785371 + (26520249784568590873139937716602595447105742900 : Int) * 7) * (61501165235981856576363866080433035979342946497597 : Int) = (8971522496489388218449674718363794736607303985671 : Int) * 7 * 8785880747997408082337695154347576568477563785371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH4)) = N3.frac (8971522496489388218449674718363794736607303985671) (61501165235981856576363866080433035979342946497597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61501165235981856576363866080433035979342946497597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61501165235981856576363866080433035979342946497597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8971522496489388218449674718363794736607303985671 : Int) * 61501165235981856576363866080433035979342946497597 = (8971522496489388218449674718363794736607303985671 : Int) * 61501165235981856576363866080433035979342946497597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH4)) = q11EdgeS002G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 3 2 q11EdgeS002G010082E0LogH4 q11EdgeS002G010082E0LogH3 q11EdgeS002G010082E0LogH4_exact hBridge32
theorem q11EdgeS002G010082E0LogH2_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 2 4 = q11EdgeS002G010082E0LogH2 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH2 = N3.frac (56030078433302024704816048169060334071307081930948109081675292857548782432) (274820837087303648572726273637387789199988759433489192748023269431150887785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH3 = N3.frac (8971522496489388218449674718363794736607303985671) (61501165235981856576363866080433035979342946497597) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61501165235981856576363866080433035979342946497597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54964167417460729714545254727477557839997751886697838549604653886230177557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (8971522496489388218449674718363794736607303985671 : Int) * (54964167417460729714545254727477557839997751886697838549604653886230177557 : Int) = (213182203168258998054158688316555246261866008850054106414127794263720975 : Int) * 893709366425197541962681 * 61501165235981856576363866080433035979342946497597 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH3) = N3.frac (213182203168258998054158688316555246261866008850054106414127794263720975) (54964167417460729714545254727477557839997751886697838549604653886230177557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54964167417460729714545254727477557839997751886697838549604653886230177557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274820837087303648572726273637387789199988759433489192748023269431150887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54964167417460729714545254727477557839997751886697838549604653886230177557 + (213182203168258998054158688316555246261866008850054106414127794263720975 : Int) * 5) * (274820837087303648572726273637387789199988759433489192748023269431150887785 : Int) = (56030078433302024704816048169060334071307081930948109081675292857548782432 : Int) * 5 * 54964167417460729714545254727477557839997751886697838549604653886230177557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH3)) = N3.frac (56030078433302024704816048169060334071307081930948109081675292857548782432) (274820837087303648572726273637387789199988759433489192748023269431150887785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (274820837087303648572726273637387789199988759433489192748023269431150887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274820837087303648572726273637387789199988759433489192748023269431150887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56030078433302024704816048169060334071307081930948109081675292857548782432 : Int) * 274820837087303648572726273637387789199988759433489192748023269431150887785 = (56030078433302024704816048169060334071307081930948109081675292857548782432 : Int) * 274820837087303648572726273637387789199988759433489192748023269431150887785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH3)) = q11EdgeS002G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 2 3 q11EdgeS002G010082E0LogH3 q11EdgeS002G010082E0LogH2 q11EdgeS002G010082E0LogH3_exact hBridge32
theorem q11EdgeS002G010082E0LogH1_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 1 5 = q11EdgeS002G010082E0LogH1 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH1 = N3.frac (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637) (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH2 = N3.frac (56030078433302024704816048169060334071307081930948109081675292857548782432) (274820837087303648572726273637387789199988759433489192748023269431150887785) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274820837087303648572726273637387789199988759433489192748023269431150887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (56030078433302024704816048169060334071307081930948109081675292857548782432 : Int) * (49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317 : Int) = (266278450926822741268269776068323646587081156059732813236730717137864382068916405801129548297440 : Int) * 893709366425197541962681 * 274820837087303648572726273637387789199988759433489192748023269431150887785 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH2) = N3.frac (266278450926822741268269776068323646587081156059732813236730717137864382068916405801129548297440) (49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317 + (266278450926822741268269776068323646587081156059732813236730717137864382068916405801129548297440 : Int) * 3) * (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 : Int) = (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637 : Int) * 3 * 49121991238747314965013182973101257982082943372641167530456442120657275381887021927079740897750317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH2)) = N3.frac (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637) (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637 : Int) * 147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 = (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637 : Int) * 147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH2)) = q11EdgeS002G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 1 4 q11EdgeS002G010082E0LogH2 q11EdgeS002G010082E0LogH1 q11EdgeS002G010082E0LogH2_exact hBridge32
theorem q11EdgeS002G010082E0LogH0_exact : hsum (q11EdgeS002G010082E0LogY ^ 2) 0 6 = q11EdgeS002G010082E0LogH0 := by
  have hBridge1 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt2 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge6 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge8 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E0LogH0 = N3.frac (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652) (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E0LogH1 = N3.frac (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637) (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951) := rfl
  have hInt19 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23762098713086714295225 : Int) * (49920826591527783188817992301306228921844186840820365970166634272070868528093771144483129542642637 : Int) * (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) = (395407869768922454303229607176445868595281458401549794784350177975948816654307386640435464677649059833939604617163502775 : Int) * 893709366425197541962681 * 147365973716241944895039548919303773946248830117923502591369326361971826145661065781239222693250951 := rfl
  have hBridge23 : ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH1) = N3.frac (395407869768922454303229607176445868595281458401549794784350177975948816654307386640435464677649059833939604617163502775) (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 + (395407869768922454303229607176445868595281458401549794784350177975948816654307386640435464677649059833939604617163502775 : Int) * 1) * (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) = (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652 : Int) * 1 * 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH1)) = N3.frac (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652) (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652 : Int) * 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 = (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652 : Int) * 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082E0LogY ^ 2) * q11EdgeS002G010082E0LogH1)) = q11EdgeS002G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 0 5 q11EdgeS002G010082E0LogH1 q11EdgeS002G010082E0LogH0 q11EdgeS002G010082E0LogH1_exact hBridge32
theorem q11EdgeS002G010082E0LogP0_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082E0LogP0 := by
  have hBridge1 : q11EdgeS002G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082E0LogP1_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082E0LogP1 := by
  have hBridge1 : q11EdgeS002G010082E0LogP1 = N3.frac (23762098713086714295225) (893709366425197541962681) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23762098713086714295225 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 1 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP0 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23762098713086714295225 : Int) * 893709366425197541962681 = (23762098713086714295225 : Int) * 893709366425197541962681 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP0 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 0 q11EdgeS002G010082E0LogP0 q11EdgeS002G010082E0LogP1 q11EdgeS002G010082E0LogP0_exact hBridge19
theorem q11EdgeS002G010082E0LogP2_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082E0LogP2 := by
  have hBridge1 : q11EdgeS002G010082E0LogP2 = N3.frac (564637335250477283654936868459846368457800625) (798716431636128007485245014031597869861596707761) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP1 = N3.frac (23762098713086714295225) (893709366425197541962681) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798716431636128007485245014031597869861596707761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23762098713086714295225 : Int) * (23762098713086714295225 : Int) * (798716431636128007485245014031597869861596707761 : Int) = (564637335250477283654936868459846368457800625 : Int) * 893709366425197541962681 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP1 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (564637335250477283654936868459846368457800625) (798716431636128007485245014031597869861596707761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798716431636128007485245014031597869861596707761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798716431636128007485245014031597869861596707761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (564637335250477283654936868459846368457800625 : Int) * 798716431636128007485245014031597869861596707761 = (564637335250477283654936868459846368457800625 : Int) * 798716431636128007485245014031597869861596707761 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP1 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 1 q11EdgeS002G010082E0LogP1 q11EdgeS002G010082E0LogP2 q11EdgeS002G010082E0LogP1_exact hBridge19
theorem q11EdgeS002G010082E0LogP3_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082E0LogP3 := by
  have hBridge1 : q11EdgeS002G010082E0LogP3 = N3.frac (13416968097316077923156678484622975946749192135175689476350439515625) (713820356070918567721366944512695556363607167359712188955904595925067241) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP2 = N3.frac (564637335250477283654936868459846368457800625) (798716431636128007485245014031597869861596707761) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (798716431636128007485245014031597869861596707761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713820356070918567721366944512695556363607167359712188955904595925067241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (564637335250477283654936868459846368457800625 : Int) * (23762098713086714295225 : Int) * (713820356070918567721366944512695556363607167359712188955904595925067241 : Int) = (13416968097316077923156678484622975946749192135175689476350439515625 : Int) * 798716431636128007485245014031597869861596707761 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP2 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (13416968097316077923156678484622975946749192135175689476350439515625) (713820356070918567721366944512695556363607167359712188955904595925067241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713820356070918567721366944512695556363607167359712188955904595925067241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713820356070918567721366944512695556363607167359712188955904595925067241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13416968097316077923156678484622975946749192135175689476350439515625 : Int) * 713820356070918567721366944512695556363607167359712188955904595925067241 = (13416968097316077923156678484622975946749192135175689476350439515625 : Int) * 713820356070918567721366944512695556363607167359712188955904595925067241 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP2 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 2 q11EdgeS002G010082E0LogP2 q11EdgeS002G010082E0LogP3 q11EdgeS002G010082E0LogP2_exact hBridge19
theorem q11EdgeS002G010082E0LogP4_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082E0LogP4 := by
  have hBridge1 : q11EdgeS002G010082E0LogP4 = N3.frac (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625) (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP3 = N3.frac (13416968097316077923156678484622975946749192135175689476350439515625) (713820356070918567721366944512695556363607167359712188955904595925067241) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (713820356070918567721366944512695556363607167359712188955904595925067241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13416968097316077923156678484622975946749192135175689476350439515625 : Int) * (23762098713086714295225 : Int) * (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 : Int) = (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625 : Int) * 713820356070918567721366944512695556363607167359712188955904595925067241 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP3 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625) (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625 : Int) * 637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 = (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625 : Int) * 637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP3 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 3 q11EdgeS002G010082E0LogP3 q11EdgeS002G010082E0LogP4 q11EdgeS002G010082E0LogP3_exact hBridge19
theorem q11EdgeS002G010082E0LogP5_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082E0LogP5 := by
  have hBridge1 : q11EdgeS002G010082E0LogP5 = N3.frac (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625) (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP4 = N3.frac (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625) (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318815320358759876904664095627982120116524937328112456260714295595712333558341412250390625 : Int) * (23762098713086714295225 : Int) * (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 : Int) = (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625 : Int) * 637947938165549545000171207442873480286791472371963214681252495073471108855675609442594037633121 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP4 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625) (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625 : Int) * 570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 = (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625 : Int) * 570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP4 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 4 q11EdgeS002G010082E0LogP4 q11EdgeS002G010082E0LogP5 q11EdgeS002G010082E0LogP4_exact hBridge19
theorem q11EdgeS002G010082E0LogP6_exact : (q11EdgeS002G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082E0LogP6 := by
  have hBridge1 : q11EdgeS002G010082E0LogP6 = N3.frac (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625) (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081) := rfl
  have hBridge2 : q11EdgeS002G010082E0LogP5 = N3.frac (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625) (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401) := rfl
  have hBridge3 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hInt4 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge8 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge10 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge9.trans hBridge8
  have hInt11 : (570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7575721113609216615084199587299778564775631096651552410448532522059769088562555698985961196042989429277822265625 : Int) * (23762098713086714295225 : Int) * (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 : Int) = (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625 : Int) * 570140047630194382111843556204115982799342424892122354476400957097467567292640197446405164341434726347956380098151557401 * 893709366425197541962681 := rfl
  have hBridge15 : (q11EdgeS002G010082E0LogP5 * (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625) (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625 : Int) * 509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 = (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625 : Int) * 509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 := rfl
  have hBridge19 : (q11EdgeS002G010082E0LogP5 * (q11EdgeS002G010082E0LogY ^ 2)) = q11EdgeS002G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0LogY ^ 2) 5 q11EdgeS002G010082E0LogP5 q11EdgeS002G010082E0LogP6 q11EdgeS002G010082E0LogP5_exact hBridge19
def q11EdgeS002G010082E0LogPositive : QI := ⟨((481142618045 : Rat) / 274877906944), ((962285236221 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082E0LogPositive_exact : logPos q11EdgeS002G010082E0LogArgument q11EdgeS002G010082E0LogK = q11EdgeS002G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082E0LogArgument q11EdgeS002G010082E0LogK q11EdgeS002G010082E0LogDown q11EdgeS002G010082E0LogUp q11EdgeS002G010082E0LogY q11EdgeS002G010082E0LogH0 q11EdgeS002G010082E0LogP6 q11EdgeS002G010082E0LogPositive
    q11EdgeS002G010082E0LogDown_exact q11EdgeS002G010082E0LogUp_exact q11EdgeS002G010082E0LogY_exact q11EdgeS002G010082E0LogH0_exact q11EdgeS002G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0LogDown = N3.frac (395606215403) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082E0LogUp = N3.frac (791212430807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082E0LogY = N3.frac (-154149598485) (945362029291) := rfl
  have hBridge7 : q11EdgeS002G010082E0LogH0 = N3.frac (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652) (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877) := rfl
  have hBridge8 : q11EdgeS002G010082E0LogP6 = N3.frac (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625) (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395606215403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395606215402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945362029291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945362029290 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154149598485 : Int) * 1 < (0 : Int) * 945362029291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154149598484 rfl
  have hBridge16 : q11EdgeS002G010082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082E0LogY) = N3.frac (154149598485) (945362029291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154149598485) (945362029291))
  have hInt18 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154149598485 : Int) * (44296191537293889876915183434893376544144648175094971089467223874480951498187602590013633118968122988626580872174833422652 : Int) * (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) = (-6828240139888508027970281596888937133065814393952477770184055572818844711226378144455347615965034396210885663044131680823564103882220 : Int) * 945362029291 * 43900783667524967422611953827716930675549366716693421294682873696505002681533295203373197654290473928792641267557669919877 := rfl
  have hBridge22 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0) = N3.frac (-6828240139888508027970281596888937133065814393952477770184055572818844711226378144455347615965034396210885663044131680823564103882220) (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6828240139888508027970281596888937133065814393952477770184055572818844711226378144455347615965034396210885663044131680823564103882220 : Int) * (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) = (-13656480279777016055940563193777874266131628787904955540368111145637689422452756288910695231930068792421771326088263361647128207764440 : Int) * 1 * 41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) = N3.frac (-13656480279777016055940563193777874266131628787904955540368111145637689422452756288910695231930068792421771326088263361647128207764440) (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481699296424636092448336600016887835029639108369081488375542342803818593622015839398987536696890608993989102818228434405441487369977199374314476165595804571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154149598485 : Int) * (180015032924397416231418250774852585850485946974549713002571855619849277592195392436706066567323434682399210864612507979111484619140625 : Int) * (481699296424636092448336600016887835029639108369081488375542342803818593622015839398987536696890608993989102818228434405441487369977199374314476165595804571 : Int) = (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 945362029291 * 509539500741212970520781965525019286618564300262454561731892941661440209588253664045571392903521549900397291921709733125132694567494190371352081 := rfl
  have hBridge32 : ((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) = N3.frac (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125) (481699296424636092448336600016887835029639108369081488375542342803818593622015839398987536696890608993989102818228434405441487369977199374314476165595804571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945362029291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154149598485 : Int) * (-154149598485 : Int) * (893709366425197541962681 : Int) = (23762098713086714295225 : Int) * 945362029291 * 945362029291 := rfl
  have hBridge37 : (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) = N3.frac (23762098713086714295225) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082E0LogY ^ 2) = (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogY) := pow_two q11EdgeS002G010082E0LogY
  have hBridge39 : (q11EdgeS002G010082E0LogY ^ 2) = N3.frac (23762098713086714295225) (893709366425197541962681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 893709366425197541962681 - (23762098713086714295225 : Int) * 1) * (893709366425197541962681 : Int) = (869947267712110827667456 : Int) * 1 * 893709366425197541962681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2)) = N3.frac (869947267712110827667456) (893709366425197541962681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (481699296424636092448336600016887835029639108369081488375542342803818593622015839398987536696890608993989102818228434405441487369977199374314476165595804571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (893709366425197541962681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (468891792484679731047830686992684079137966560336965458990461940131015809980661013586501393611969694784135577834822970173285629729365223898426156075865604096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (869947267712110827667456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 893709366425197541962681 * (468891792484679731047830686992684079137966560336965458990461940131015809980661013586501393611969694784135577834822970173285629729365223898426156075865604096 : Int) = (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 481699296424636092448336600016887835029639108369081488375542342803818593622015839398987536696890608993989102818228434405441487369977199374314476165595804571 * (869947267712110827667456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))) = N3.frac (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125) (468891792484679731047830686992684079137966560336965458990461940131015809980661013586501393611969694784135577834822970173285629729365223898426156075865604096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (468891792484679731047830686992684079137966560336965458990461940131015809980661013586501393611969694784135577834822970173285629729365223898426156075865604096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * (234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 : Int) = (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 1 * 468891792484679731047830686992684079137966560336965458990461940131015809980661013586501393611969694784135577834822970173285629729365223898426156075865604096 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2)))) = N3.frac (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125) (234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G010082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G010082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791212430807 : Int) * 549755813888 - (395606215403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791212430806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395606215403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (791212430806 : Int) = (1 : Int) * 1099511627776 * (395606215403 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) / q11EdgeS002G010082E0LogDown) = N3.frac (1) (791212430806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13656480279777016055940563193777874266131628787904955540368111145637689422452756288910695231930068792421771326088263361647128207764440 : Int) * 234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 - (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207) * (368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504 : Int) = (-121228752145201241831705523212878304397392777274314097861216607629124933075982779472204153172333626201652246708306750459955011669784458295423234592008192305 : Int) * 41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 * 234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) = N3.frac (-121228752145201241831705523212878304397392777274314097861216607629124933075982779472204153172333626201652246708306750459955011669784458295423234592008192305) (368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-121228752145201241831705523212878304397392777274314097861216607629124933075982779472204153172333626201652246708306750459955011669784458295423234592008192305 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504) * (175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000 : Int) = (307497339938919476043068605332552799083866737596753527137038177045188202293262819823564618432905738923311250836705004133462479938664038040181709757868548175779633291251227 : Int) * 368414979809391217251866968351394633608402297407615717778220095817226707841947939246536809266547617330392239727360905136152994787358390205906265488180117504 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogK : Rat) * L2.lo)) = N3.frac (307497339938919476043068605332552799083866737596753527137038177045188202293262819823564618432905738923311250836705004133462479938664038040181709757868548175779633291251227) (175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13656480279777016055940563193777874266131628787904955540368111145637689422452756288910695231930068792421771326088263361647128207764440 : Int) * 234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 + (27749245046559917072644545199044566243916400968261838773018435316161156937054227313785245937316589677422961851260867800088894121092780489501953125 : Int) * 41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207) * (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) = (-848601264405925301797620486891968136402768983554037863726755800397468954576334003690236071303059972790600754054842092491945990086535537403921471375014377385 : Int) * 41502133935396592658049102670204872584955316835543226640650993986031415789347712564843042682859683506093540782246109318826470097117207 * 234445896242339865523915343496342039568983280168482729495230970065507904990330506793250696805984847392067788917411485086642814864682611949213078037932802048 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) = N3.frac (-848601264405925301797620486891968136402768983554037863726755800397468954576334003690236071303059972790600754054842092491945990086535537403921471375014377385) (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791212430806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-848601264405925301797620486891968136402768983554037863726755800397468954576334003690236071303059972790600754054842092491945990086535537403921471375014377385 : Int) * 791212430806 + (1 : Int) * 2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528) * (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) = (-848601264402665867594800095719284166443808047300374228208036232510549421532770161648748959062814776947016490001528586217631214370922270639738790726898038697 : Int) * 2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 * 791212430806 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) / q11EdgeS002G010082E0LogDown)) = N3.frac (-848601264402665867594800095719284166443808047300374228208036232510549421532770161648748959062814776947016490001528586217631214370922270639738790726898038697) (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-848601264402665867594800095719284166443808047300374228208036232510549421532770161648748959062814776947016490001528586217631214370922270639738790726898038697 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528) * (1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000 : Int) = (2152481379865091716954035360345591332354801023171783311235291327765263911143539848565692510957163556361306554867791736967795301175187906915848319617571174831319951146769731 : Int) * 2578904858665738520763068778459762435258816081853310024447540670720586954893635574725757664865833321312745678091526335953070963511508731441343858417260822528 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) / q11EdgeS002G010082E0LogDown)) + ((q11EdgeS002G010082E0LogK : Rat) * L2.hi)) = N3.frac (2152481379865091716954035360345591332354801023171783311235291327765263911143539848565692510957163556361306554867791736967795301175187906915848319617571174831319951146769731) (1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924570472180 : Int) * 175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000 ≤ (307497339938919476043068605332552799083866737596753527137038177045188202293262819823564618432905738923311250836705004133462479938664038040181709757868548175779633291251227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9089119013449998984793761404178964058529067521018391933240359008377158608714759902740635199148745617632308321573712921017629151908697379013039977979977931996898527281152 rfl
  have hInt115 : (307497339938919476043068605332552799083866737596753527137038177045188202293262819823564618432905738923311250836705004133462479938664038040181709757868548175779633291251227 : Int) * 1099511627776 < ((1924570472180 : Int)+1) * 175673952011771782518323406387040440372658871368224963082418487461675027771924943564670948632501419701763267387085392540050980943373866179421551460352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166584832998321783533529644982861476314129803847206571149178128453297869163210183661930313433352674084130959065511679619033351791465168800408511482372022068003101472718847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogK : Rat) * L2.lo))) = N3.frac (1924570472180) 1099511627776 := root129_rdn_cert (1924570472180 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924570472442 : Int)-1) * 1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000 < (2152481379865091716954035360345591332354801023171783311235291327765263911143539848565692510957163556361306554867791736967795301175187906915848319617571174831319951146769731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 885311864329394838699847148238468976875806083366872883841865810084034857427899866677316241504991873505158388312072226193314765760424991602101409206657712049584816055648255 rfl
  have hInt119 : (2152481379865091716954035360345591332354801023171783311235291327765263911143539848565692510957163556361306554867791736967795301175187906915848319617571174831319951146769731 : Int) * 1099511627776 ≤ (1924570472442 : Int) * 1229717664082402477628263844709283082608612099577574741576929412231725194403474604952696640427509937912342871709597747780356866603617063255950860222464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344405799753007638928416696470814105732806016210701857735063602147690336975574738275380398922518064407184483397525521587042100843192071653849451015806287950415183944351744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) / q11EdgeS002G010082E0LogDown)) + ((q11EdgeS002G010082E0LogK : Rat) * L2.hi))) = N3.frac (1924570472442) 1099511627776 := root129_rup_cert (1924570472442 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082E0LogPositive.lo = N3.frac (481142618045) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G010082E0LogPositive.hi = N3.frac (962285236221) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924570472180 : Int) * 274877906944 = (481142618045 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogK : Rat) * L2.lo))) = q11EdgeS002G010082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924570472442 : Int) * 549755813888 = (962285236221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082E0LogY * q11EdgeS002G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E0LogY) * q11EdgeS002G010082E0LogP6) / ((1 : Rat) - (q11EdgeS002G010082E0LogY ^ 2))))) + ((q11EdgeS002G010082E0LogUp - q11EdgeS002G010082E0LogDown) / q11EdgeS002G010082E0LogDown)) + ((q11EdgeS002G010082E0LogK : Rat) * L2.hi))) = q11EdgeS002G010082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082E0LogValue : QI := ⟨((481142618045 : Rat) / 274877906944), ((962285236221 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082E0LogValue_exact : logI q11EdgeS002G010082E0LogArgument = q11EdgeS002G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082E0LogArgument q11EdgeS002G010082E0LogK q11EdgeS002G010082E0LogPositive q11EdgeS002G010082E0LogValue q11EdgeS002G010082E0LogK_exact q11EdgeS002G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0LogArgument = N3.frac (372007384789430596395767962611905563441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (372007384789430596395767962611905563441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372007384789430596395767962611905563440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082E0LogPositive.lo = N3.frac (481142618045) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G010082E0LogPositive.hi = N3.frac (962285236221) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082E0LogValue.lo = N3.frac (481142618045) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G010082E0LogValue.hi = N3.frac (962285236221) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481142618045 : Int) * 274877906944 = (481142618045 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G010082E0LogPositive.lo = q11EdgeS002G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (962285236221 : Int) * 549755813888 = (962285236221 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082E0LogPositive.hi = q11EdgeS002G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082E0AtanMagnitude : Rat := ((19245391908069126521 : Rat) / 1273685634000000000)
def q11EdgeS002G010082E0AtanReduced : Rat := ((1273685634000000000 : Rat) / 19245391908069126521)
def q11EdgeS002G010082E0AtanRatio : Rat := ((1273685634000000000 : Rat) / 19245391908069126521)
def q11EdgeS002G010082E0AtanDown : Rat := ((36383570971 : Rat) / 549755813888)
def q11EdgeS002G010082E0AtanUp : Rat := ((72767141943 : Rat) / 1099511627776)
def q11EdgeS002G010082E0AtanIndex : Nat := 0
theorem q11EdgeS002G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082E0AtanArgument = q11EdgeS002G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082E0AtanArgument = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (19245391908069126521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19245391908069126521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082E0AtanMagnitude = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19245391908069126521 : Int) * 1273685634000000000 = (19245391908069126521 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082E0AtanArgument = q11EdgeS002G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082E0AtanMagnitude = q11EdgeS002G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G010082E0AtanMagnitude = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (19245391908069126521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17971706274069126520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (19245391908069126521 : Int) = (1273685634000000000 : Int) * 1 * (19245391908069126521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082E0AtanMagnitude) = N3.frac (1273685634000000000) (19245391908069126521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082E0AtanReduced = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hInt14 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 19245391908069126521 = (1273685634000000000 : Int) * 19245391908069126521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082E0AtanMagnitude) = q11EdgeS002G010082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082E0AtanIndex_exact : atIdx q11EdgeS002G010082E0AtanReduced = q11EdgeS002G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G010082E0AtanReduced = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19245391908069126521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19245391908069126520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1273685634000000000 : Int) * 8 < (1 : Int) * 19245391908069126521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9055906836069126520 rfl
  have hBridge13 : q11EdgeS002G010082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082E0AtanIndex]
theorem q11EdgeS002G010082E0AtanRatio_exact : (q11EdgeS002G010082E0AtanReduced - (q11EdgeS002G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082E0AtanReduced * ((q11EdgeS002G010082E0AtanIndex : Rat) / 4)) = q11EdgeS002G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G010082E0AtanReduced = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 1 - (0 : Int) * 19245391908069126521) * (19245391908069126521 : Int) = (1273685634000000000 : Int) * 19245391908069126521 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082E0AtanReduced - ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273685634000000000) (19245391908069126521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19245391908069126521 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082E0AtanReduced * ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082E0AtanReduced * ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1273685634000000000 : Int) * 1 * (19245391908069126521 : Int) = (1273685634000000000 : Int) * 19245391908069126521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082E0AtanReduced - ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082E0AtanReduced * ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1273685634000000000) (19245391908069126521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082E0AtanRatio = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hInt35 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19245391908069126521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1273685634000000000 : Int) * 19245391908069126521 = (1273685634000000000 : Int) * 19245391908069126521 := rfl
  have hBridge38 : ((q11EdgeS002G010082E0AtanReduced - ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082E0AtanReduced * ((q11EdgeS002G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082E0AtanDown_exact : rdn q11EdgeS002G010082E0AtanRatio = q11EdgeS002G010082E0AtanDown := by
  have hBridge1 : q11EdgeS002G010082E0AtanRatio = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hInt2 : 0 < (19245391908069126521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72767141942 : Int) * 19245391908069126521 ≤ (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10362225282436356218 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 < ((72767141942 : Int)+1) * 19245391908069126521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8883166625632770302 rfl
  have hBridge5 : (rdn q11EdgeS002G010082E0AtanRatio) = N3.frac (72767141942) 1099511627776 := root129_rdn_cert (72767141942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72767141942 : Int) * 549755813888 = (36383570971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082E0AtanRatio) = q11EdgeS002G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082E0AtanUp_exact : rup q11EdgeS002G010082E0AtanRatio = q11EdgeS002G010082E0AtanUp := by
  have hBridge1 : q11EdgeS002G010082E0AtanRatio = N3.frac (1273685634000000000) (19245391908069126521) := rfl
  have hInt2 : 0 < (19245391908069126521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72767141943 : Int)-1) * 19245391908069126521 < (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10362225282436356217 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 ≤ (72767141943 : Int) * 19245391908069126521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8883166625632770303 rfl
  have hBridge5 : (rup q11EdgeS002G010082E0AtanRatio) = N3.frac (72767141943) 1099511627776 := root129_rup_cert (72767141943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082E0AtanUp = N3.frac (72767141943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72767141943 : Int) * 1099511627776 = (72767141943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082E0AtanRatio) = q11EdgeS002G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082E0AtanH0 : Rat := ((793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887 : Rat) / (315 * 2 ^ 390))
def q11EdgeS002G010082E0AtanH1 : Rat := ((873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153 : Rat) / (315 * 2 ^ 312))
def q11EdgeS002G010082E0AtanH2 : Rat := ((1733817251894293263422494527935473733630772310999880256808480193894753447 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G010082E0AtanH3 : Rat := ((819304124856799645165492256207474288112748545869 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G010082E0AtanH4 : Rat := ((301148375073710371408765 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082E0AtanP1 : Rat := ((1323764236601793882841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082E0AtanP2 : Rat := ((1752351754105930135459135626376847234231281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082E0AtanP3 : Rat := ((2319700582031851035042084142312954951993842294058250402811349321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082E0AtanP4 : Rat := ((3070736670118130233357769014009104654772091704235200292838179499381577966306998900961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082E0AtanP5 : Rat := ((4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082E0AtanP6 : Rat := ((5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082E0AtanH6_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 6 0 = q11EdgeS002G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082E0AtanH5_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 5 1 = q11EdgeS002G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1323764236601793882841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH6)) = q11EdgeS002G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 5 0 q11EdgeS002G010082E0AtanH6 q11EdgeS002G010082E0AtanH5 q11EdgeS002G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a8f533b53a95a058 : q11EdgeS002G010082E0AtanH4 = N3.frac (301148375073710371408765) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanH4_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 4 2 = q11EdgeS002G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH4 = N3.frac (301148375073710371408765) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8f533b53a95a058
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1323764236601793882841 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-120342203327435807531 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH5) = N3.frac (-120342203327435807531) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-120342203327435807531 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301148375073710371408765 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH5)) = N3.frac (301148375073710371408765) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301148375073710371408765 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301148375073710371408765 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH5)) = q11EdgeS002G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 4 1 q11EdgeS002G010082E0AtanH5 q11EdgeS002G010082E0AtanH4 q11EdgeS002G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b65c14fc8ab3baa : q11EdgeS002G010082E0AtanH3 = N3.frac (819304124856799645165492256207474288112748545869) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanH3_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 3 3 = q11EdgeS002G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH3 = N3.frac (819304124856799645165492256207474288112748545869) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b65c14fc8ab3baa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH4 = N3.frac (301148375073710371408765) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a8f533b53a95a058
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1323764236601793882841 : Int) * (301148375073710371408765 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-398649448833320903440066027919272920530501365 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH4) = N3.frac (-398649448833320903440066027919272920530501365) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-398649448833320903440066027919272920530501365 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (819304124856799645165492256207474288112748545869 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH4)) = N3.frac (819304124856799645165492256207474288112748545869) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (819304124856799645165492256207474288112748545869 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (819304124856799645165492256207474288112748545869 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH4)) = q11EdgeS002G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 3 2 q11EdgeS002G010082E0AtanH4 q11EdgeS002G010082E0AtanH3 q11EdgeS002G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6132d8ee928b488d : q11EdgeS002G010082E0AtanH2 = N3.frac (1733817251894293263422494527935473733630772310999880256808480193894753447) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanH2_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 2 4 = q11EdgeS002G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH2 = N3.frac (1733817251894293263422494527935473733630772310999880256808480193894753447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6132d8ee928b488d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH3 = N3.frac (819304124856799645165492256207474288112748545869) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b65c14fc8ab3baa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1323764236601793882841 : Int) * (819304124856799645165492256207474288112748545869 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1084565499385762202212789871667336077381429997411431018495182100533829 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH3) = N3.frac (-1084565499385762202212789871667336077381429997411431018495182100533829) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1084565499385762202212789871667336077381429997411431018495182100533829 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1733817251894293263422494527935473733630772310999880256808480193894753447 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH3)) = N3.frac (1733817251894293263422494527935473733630772310999880256808480193894753447) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1733817251894293263422494527935473733630772310999880256808480193894753447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1733817251894293263422494527935473733630772310999880256808480193894753447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH3)) = q11EdgeS002G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 2 3 q11EdgeS002G010082E0AtanH3 q11EdgeS002G010082E0AtanH2 q11EdgeS002G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3de97343f715efec : q11EdgeS002G010082E0AtanH1 = N3.frac (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanH1_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 1 5 = q11EdgeS002G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH1 = N3.frac (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3de97343f715efec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH2 = N3.frac (1733817251894293263422494527935473733630772310999880256808480193894753447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6132d8ee928b488d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1323764236601793882841 : Int) * (1733817251894293263422494527935473733630772310999880256808480193894753447 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-2295165270860869290768604119471255266926170896025140717923770337023051683556289711368498902927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH2) = N3.frac (-2295165270860869290768604119471255266926170896025140717923770337023051683556289711368498902927) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-2295165270860869290768604119471255266926170896025140717923770337023051683556289711368498902927 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH2)) = N3.frac (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH2)) = q11EdgeS002G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 1 4 q11EdgeS002G010082E0AtanH2 q11EdgeS002G010082E0AtanH1 q11EdgeS002G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe6bb085f889272b : q11EdgeS002G010082E0AtanH0 = N3.frac (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanH0_exact : hsum (-q11EdgeS002G010082E0AtanDown ^ 2) 0 6 = q11EdgeS002G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge8 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (-1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E0AtanH0 = N3.frac (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe6bb085f889272b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E0AtanH1 = N3.frac (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3de97343f715efec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1323764236601793882841 : Int) * (873793267431074906691564517551634104238089355851820721955667514121309257718659560883987044567153 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-1156696277608683999723001064661685894746739500542874314593792390005939173252737373058758281407517847631315118038921673 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH1) = N3.frac (-1156696277608683999723001064661685894746739500542874314593792390005939173252737373058758281407517847631315118038921673) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-1156696277608683999723001064661685894746739500542874314593792390005939173252737373058758281407517847631315118038921673 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH1)) = N3.frac (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082E0AtanDown ^ 2)) * q11EdgeS002G010082E0AtanH1)) = q11EdgeS002G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E0AtanDown ^ 2) 0 5 q11EdgeS002G010082E0AtanH1 q11EdgeS002G010082E0AtanH0 q11EdgeS002G010082E0AtanH1_exact hBridge33
theorem q11EdgeS002G010082E0AtanP0_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a6c744da514a7e53 : q11EdgeS002G010082E0AtanP1 = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP1_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP1 = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6c744da514a7e53
  have hBridge2 : q11EdgeS002G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP0 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1323764236601793882841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1323764236601793882841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP0 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 0 q11EdgeS002G010082E0AtanP0 q11EdgeS002G010082E0AtanP1 q11EdgeS002G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f143ba30d0da84de : q11EdgeS002G010082E0AtanP2 = N3.frac (1752351754105930135459135626376847234231281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP2_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP2 = N3.frac (1752351754105930135459135626376847234231281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f143ba30d0da84de
  have hBridge2 : q11EdgeS002G010082E0AtanP1 = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6c744da514a7e53
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1323764236601793882841 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1752351754105930135459135626376847234231281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP1 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (1752351754105930135459135626376847234231281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1752351754105930135459135626376847234231281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1752351754105930135459135626376847234231281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP1 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 1 q11EdgeS002G010082E0AtanP1 q11EdgeS002G010082E0AtanP2 q11EdgeS002G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f95e2d66985b4c9 : q11EdgeS002G010082E0AtanP3 = N3.frac (2319700582031851035042084142312954951993842294058250402811349321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP3_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP3 = N3.frac (2319700582031851035042084142312954951993842294058250402811349321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f95e2d66985b4c9
  have hBridge2 : q11EdgeS002G010082E0AtanP2 = N3.frac (1752351754105930135459135626376847234231281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f143ba30d0da84de
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1752351754105930135459135626376847234231281 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2319700582031851035042084142312954951993842294058250402811349321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP2 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (2319700582031851035042084142312954951993842294058250402811349321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2319700582031851035042084142312954951993842294058250402811349321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2319700582031851035042084142312954951993842294058250402811349321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP2 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 2 q11EdgeS002G010082E0AtanP2 q11EdgeS002G010082E0AtanP3 q11EdgeS002G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4238ab9da8072a9 : q11EdgeS002G010082E0AtanP4 = N3.frac (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP4_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP4 = N3.frac (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4238ab9da8072a9
  have hBridge2 : q11EdgeS002G010082E0AtanP3 = N3.frac (2319700582031851035042084142312954951993842294058250402811349321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0f95e2d66985b4c9
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2319700582031851035042084142312954951993842294058250402811349321 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP3 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP3 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 3 q11EdgeS002G010082E0AtanP3 q11EdgeS002G010082E0AtanP4 q11EdgeS002G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd5f2328b32b167e : q11EdgeS002G010082E0AtanP5 = N3.frac (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP5_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP5 = N3.frac (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd5f2328b32b167e
  have hBridge2 : q11EdgeS002G010082E0AtanP4 = N3.frac (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4238ab9da8072a9
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3070736670118130233357769014009104654772091704235200292838179499381577966306998900961 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP4 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP4 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 4 q11EdgeS002G010082E0AtanP4 q11EdgeS002G010082E0AtanP5 q11EdgeS002G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2824b321e1f5920f : q11EdgeS002G010082E0AtanP6 = N3.frac (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanP6_exact : (q11EdgeS002G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G010082E0AtanP6 = N3.frac (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2824b321e1f5920f
  have hBridge2 : q11EdgeS002G010082E0AtanP5 = N3.frac (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd5f2328b32b167e
  have hBridge3 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36383570971 : Int) * (36383570971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1323764236601793882841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E0AtanDown ^ 2) = (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanDown) := pow_two q11EdgeS002G010082E0AtanDown
  have hBridge10 : (q11EdgeS002G010082E0AtanDown ^ 2) = N3.frac (1323764236601793882841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4064931383924061242001981344777520956422156943300071786570935105166145314065383504192938972839239796310201 : Int) * (1323764236601793882841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E0AtanP5 * (q11EdgeS002G010082E0AtanDown ^ 2)) = N3.frac (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E0AtanP5 * (q11EdgeS002G010082E0AtanDown ^ 2)) = q11EdgeS002G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E0AtanDown ^ 2) 5 q11EdgeS002G010082E0AtanP5 q11EdgeS002G010082E0AtanP6 q11EdgeS002G010082E0AtanP5_exact hBridge19
def q11EdgeS002G010082E0AtanSeries : QI := ⟨((113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Rat) / (4095 * 2 ^ 507)), ((113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G010082E0AtanShifted : QI := ⟨((113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Rat) / (4095 * 2 ^ 507)), ((113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G010082E0AtanPositive : QI := ⟨((49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Rat) / (78105926513671875 * 2 ^ 507)), ((49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G010082E0AtanValue : QI := ⟨((1654447645173 : Rat) / 1099511627776), ((1654447645175 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_004ecb51dea38953 : q11EdgeS002G010082E0AtanSeries.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bad5347a1fcd28c0 : q11EdgeS002G010082E0AtanSeries.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanSeries_exact : atser q11EdgeS002G010082E0AtanRatio = q11EdgeS002G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082E0AtanRatio q11EdgeS002G010082E0AtanDown q11EdgeS002G010082E0AtanUp q11EdgeS002G010082E0AtanH0 q11EdgeS002G010082E0AtanP6 q11EdgeS002G010082E0AtanSeries
    q11EdgeS002G010082E0AtanDown_exact q11EdgeS002G010082E0AtanUp_exact q11EdgeS002G010082E0AtanH0_exact q11EdgeS002G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0AtanDown = N3.frac (36383570971) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082E0AtanUp = N3.frac (72767141943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082E0AtanH0 = N3.frac (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe6bb085f889272b
  have hBridge7 : q11EdgeS002G010082E0AtanP6 = N3.frac (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2824b321e1f5920f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36383570971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36383570971 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (36383570971 : Int) * (793187748641704016919822447354233568415660804192040530511243802639587811740131028553052849417072381471030305166546488887 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (28859002746033146949978144830031668213761778897184040955164329806821360282633644286199225785479828970295216488518832153391027299277 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) = N3.frac (28859002746033146949978144830031668213761778897184040955164329806821360282633644286199225785479828970295216488518832153391027299277) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36383570971 : Int) * (5381010790278908453049864447265916928541076953179252629368067049930400882552911715447213205911180568263649200879641804687161041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) = N3.frac (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat)) = N3.frac (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((28859002746033146949978144830031668213761778897184040955164329806821360282633644286199225785479828970295216488518832153391027299277 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) - ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat))) = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((28859002746033146949978144830031668213761778897184040955164329806821360282633644286199225785479828970295216488518832153391027299277 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (195780387983829462585951564519029175478964608814769782125351426392229341120844899061671038681437874927816590939651883229893844187729740811 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (113387279031029169380255942442629595701650185125325887785391372625644796175623434218732242529596871127647893326089310586206226770548925222202859189068118409 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) + ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat))) = N3.frac (113387279031029169380255942442629595701650185125325887785391372625644796175623434218732242529596871127647893326089310586206226770548925222202859189068118409) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72767141943 : Int) * 549755813888 - (36383570971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G010082E0AtanUp - q11EdgeS002G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((113387279031029169380255942442629595701650185125325887785391372625644796175623434218732242529596871127647893326089310586206226770548925222202859189068118409 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) + ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G010082E0AtanUp - q11EdgeS002G010082E0AtanDown)) = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082E0AtanSeries.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_004ecb51dea38953
  have hBridge52 : q11EdgeS002G010082E0AtanSeries.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bad5347a1fcd28c0
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) - ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat))) = q11EdgeS002G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanH0) + ((q11EdgeS002G010082E0AtanDown * q11EdgeS002G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G010082E0AtanUp - q11EdgeS002G010082E0AtanDown)) = q11EdgeS002G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b94010b48970fe41 : q11EdgeS002G010082E0AtanShifted.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_318b4a677b0bb503 : q11EdgeS002G010082E0AtanShifted.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanShifted_exact : atanS q11EdgeS002G010082E0AtanReduced = q11EdgeS002G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082E0AtanReduced q11EdgeS002G010082E0AtanRatio q11EdgeS002G010082E0AtanIndex q11EdgeS002G010082E0AtanSeries q11EdgeS002G010082E0AtanShifted
    q11EdgeS002G010082E0AtanIndex_exact q11EdgeS002G010082E0AtanRatio_exact q11EdgeS002G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0AtanSeries.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_004ecb51dea38953
  have hBridge5 : q11EdgeS002G010082E0AtanSeries.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bad5347a1fcd28c0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082E0AtanSeries.lo) = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082E0AtanSeries.hi) = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082E0AtanShifted.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b94010b48970fe41
  have hBridge17 : q11EdgeS002G010082E0AtanShifted.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_318b4a677b0bb503
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082E0AtanSeries.lo) = q11EdgeS002G010082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082E0AtanSeries.hi) = q11EdgeS002G010082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aec141ca26edf28a : q11EdgeS002G010082E0AtanPositive.lo = N3.frac (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_509cc8cf1e091782 : q11EdgeS002G010082E0AtanPositive.hi = N3.frac (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E0AtanPositive_exact : atanP q11EdgeS002G010082E0AtanMagnitude = q11EdgeS002G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082E0AtanMagnitude q11EdgeS002G010082E0AtanReduced q11EdgeS002G010082E0AtanShifted q11EdgeS002G010082E0AtanPositive
    q11EdgeS002G010082E0AtanReduced_exact q11EdgeS002G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0AtanMagnitude = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (19245391908069126521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17971706274069126520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082E0AtanShifted.lo = N3.frac (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b94010b48970fe41
  have hBridge24 : q11EdgeS002G010082E0AtanShifted.hi = N3.frac (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_318b4a677b0bb503
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (113387279032589662582592855063174961992666178292078879654802146168463185793502572069131038942486599337126042693996963330706002175914752793053284668600498569 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082E0AtanShifted.hi) = N3.frac (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (113387279031029046038611512630068166552164538136945336037687819320682057204224807114247336397310462274893524020228106061753934789862490389081020919331407479 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082E0AtanShifted.lo) = N3.frac (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082E0AtanPositive.lo = N3.frac (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aec141ca26edf28a
  have hBridge46 : q11EdgeS002G010082E0AtanPositive.hi = N3.frac (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_509cc8cf1e091782
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082E0AtanShifted.hi) = q11EdgeS002G010082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082E0AtanShifted.lo) = q11EdgeS002G010082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082E0AtanValue_exact : atanI q11EdgeS002G010082E0AtanArgument = q11EdgeS002G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082E0AtanArgument q11EdgeS002G010082E0AtanMagnitude q11EdgeS002G010082E0AtanPositive q11EdgeS002G010082E0AtanValue
    q11EdgeS002G010082E0AtanMagnitude_exact q11EdgeS002G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0AtanArgument = N3.frac (19245391908069126521) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (19245391908069126521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19245391908069126521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082E0AtanPositive.lo = N3.frac (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aec141ca26edf28a
  have hBridge10 : q11EdgeS002G010082E0AtanPositive.hi = N3.frac (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_509cc8cf1e091782
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1654447645173 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15979954987836302408406924588548141241735619388099917271483566436058938700838415270484786418887814488557726058443834158261271108726426323952598591325191431109205752283136 rfl
  have hInt13 : (49243055418310945306182997335906957180630677033545751255891171837352154321892287206786024240473839529548228641238273905333306350453801244211208511314429619953260763787611 : Int) * 1099511627776 < ((1654447645173 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16745959414836307351612635490819579774688084661085508297203147803085758311556951678360406520747384543504971625888095750876289109914688628570302581718008568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G010082E0AtanPositive.lo) = N3.frac (1654447645173) 1099511627776 := root129_rdn_cert (1654447645173 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1654447645175 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15982541829511912187838206635815032913823281414297299823731494198934773333420429672337625216631168536267494943930546206014383267674613095998000395078731564562749170122751 rfl
  have hInt17 : (49243055418340711704661700730573266614633213954333168009187903830494297433875692796316779283480612679718947653150363956679381622209282427035786230721025756582635523559077 : Int) * 1099511627776 ≤ (1654447645175 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16743372573160697572181353443552688102600422634888125744955220040209923678974937276507567723004030495795202740401383703123176950966501856524900777964468435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G010082E0AtanPositive.hi) = N3.frac (1654447645175) 1099511627776 := root129_rup_cert (1654447645175 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082E0AtanValue.lo = N3.frac (1654447645173) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082E0AtanValue.hi = N3.frac (1654447645175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654447645173 : Int) * 1099511627776 = (1654447645173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082E0AtanPositive.lo) = q11EdgeS002G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654447645175 : Int) * 1099511627776 = (1654447645175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082E0AtanPositive.hi) = q11EdgeS002G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082E0 : EV := ⟨⟨((-66395256065 : Rat) / 1099511627776), ((-33197627875 : Rat) / 549755813888)⟩, ⟨((481142618045 : Rat) / 549755813888), ((962285236221 : Rat) / 1099511627776)⟩, ⟨((1654447645173 : Rat) / 1099511627776), ((1654447645175 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082E0AtU_exact : edge q11EdgeS002G010082E0U q11EdgeS002G010082Y = q11EdgeS002G010082E0 := by
  refine q11Edge082_exact q11EdgeS002G010082E0U q11EdgeS002G010082Y q11EdgeS002G010082E0LogArgument q11EdgeS002G010082E0AtanArgument q11EdgeS002G010082E0LogValue q11EdgeS002G010082E0AtanValue q11EdgeS002G010082E0
    q11EdgeS002G010082E0LogArgument_exact q11EdgeS002G010082E0AtanArgument_exact q11EdgeS002G010082E0LogValue_exact q11EdgeS002G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E0U = N3.frac (19245391908069126521) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (19245391908069126521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19245391908069126521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082E0LogValue.lo = N3.frac (481142618045) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G010082E0LogValue.hi = N3.frac (962285236221) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (481142618045 : Int) * (549755813888 : Int) = (481142618045 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) = N3.frac (481142618045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (962285236221 : Int) * (1099511627776 : Int) = (962285236221 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) = N3.frac (962285236221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082E0AtanValue.lo = N3.frac (1654447645173) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082E0AtanValue.hi = N3.frac (1654447645175) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((481142618045 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68613195843 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-68613195843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19245391908069126521 : Int) * (-68613195843 : Int) * (4419305048431521137699061760000 : Int) = (-1320487844063634429967318252203 : Int) * 8038669054133645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1320487844063634429967318252203) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1654447645173 : Int) * (13810328276348503555309568 : Int) = (3292572184159343038565625 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.lo) = N3.frac (3292572184159343038565625) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1320487844063634429967318252203 : Int) * 13810328276348503555309568 + (3292572184159343038565625 : Int) * 4419305048431521137699061760000) * (4419305048431521137699061760000 : Int) = (-266864745132644657626318252203 : Int) * 4419305048431521137699061760000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.lo)) = N3.frac (-266864745132644657626318252203) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((962285236221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-137226391555 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-137226391555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19245391908069126521 : Int) * (-137226391555 : Int) * (1767722019372608455079624704000 : Int) = (-528195137121224503995516186031 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-528195137121224503995516186031) (1767722019372608455079624704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1654447645175 : Int) * (13810328276348503555309568 : Int) = (3292572184163323306171875 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.hi) = N3.frac (3292572184163323306171875) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-528195137121224503995516186031 : Int) * 13810328276348503555309568 + (3292572184163323306171875 : Int) * 1767722019372608455079624704000) * (1767722019372608455079624704000 : Int) = (-106745897548319120805516186031 : Int) * 1767722019372608455079624704000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.hi)) = N3.frac (-106745897548319120805516186031) (1767722019372608455079624704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4419305048431521137699061760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-66395256065 : Int) * 4419305048431521137699061760000 ≤ (-266864745132644657626318252203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3136572012485936647909746409472 rfl
  have hInt80 : (-266864745132644657626318252203 : Int) * 1099511627776 < ((-66395256065 : Int)+1) * 4419305048431521137699061760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282733035945584489789315350527 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.lo))) = N3.frac (-66395256065) 1099511627776 := root129_rdn_cert (-66395256065 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1767722019372608455079624704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-66395255750 : Int)-1) * 1767722019372608455079624704000 < (-106745897548319120805516186031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156030809418387268317629906943 rfl
  have hInt84 : (-106745897548319120805516186031 : Int) * 1099511627776 ≤ (-66395255750 : Int) * 1767722019372608455079624704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 611691209954221186761994797056 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.hi))) = N3.frac (-66395255750) 1099511627776 := root129_rup_cert (-66395255750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082E0.g.lo = N3.frac (-66395256065) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-66395256065 : Int) * 1099511627776 = (-66395256065 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.lo))) = q11EdgeS002G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082E0.g.hi = N3.frac (-33197627875) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-66395255750 : Int) * 549755813888 = (-33197627875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E0AtanValue.hi))) = q11EdgeS002G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082E0.l.lo = N3.frac (481142618045) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (481142618045 : Int) * 549755813888 = (481142618045 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.lo) = q11EdgeS002G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082E0.l.hi = N3.frac (962285236221) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (962285236221 : Int) * 1099511627776 = (962285236221 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E0LogValue.hi) = q11EdgeS002G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082E0.a.lo = N3.frac (1654447645173) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654447645173 : Int) * 1099511627776 = (1654447645173 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082E0AtanValue.lo = q11EdgeS002G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082E0.a.hi = N3.frac (1654447645175) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654447645175 : Int) * 1099511627776 = (1654447645175 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082E0AtanValue.hi = q11EdgeS002G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082E0_exact : edge (q11EdgeS002G010082X) q11EdgeS002G010082Y = q11EdgeS002G010082E0 := by
  rw [q11EdgeS002G010082E0U_exact]
  exact q11EdgeS002G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
