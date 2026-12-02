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
def q11EdgeS002G010082E2U : Rat := ((3168053799801836521 : Rat) / 8038669054133645000)
def q11EdgeS002G010082E2LogArgument : Rat := ((11658839972696836830704928364409383441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082E2AtanArgument : Rat := ((3168053799801836521 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082E2U_exact : q11EdgeS002G010082X - 2 = q11EdgeS002G010082E2U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 1 - (2 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (3168053799801836521 : Int) * 8038669054133645000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082X - (2 : Rat)) = N3.frac (3168053799801836521) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082E2U = N3.frac (3168053799801836521) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3168053799801836521 : Int) * 8038669054133645000 = (3168053799801836521 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - (2 : Rat)) = q11EdgeS002G010082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082E2LogArgument_exact : q11EdgeS002G010082E2U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082E2LogArgument := by
  have hBridge1 : q11EdgeS002G010082E2U = N3.frac (3168053799801836521) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3168053799801836521 : Int) * (3168053799801836521 : Int) * (64620200161885910767461520986025000000 : Int) = (10036564878438854874704928364409383441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082E2U * q11EdgeS002G010082E2U) = N3.frac (10036564878438854874704928364409383441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2U ^ 2) = (q11EdgeS002G010082E2U * q11EdgeS002G010082E2U) := pow_two q11EdgeS002G010082E2U
  have hBridge8 : (q11EdgeS002G010082E2U ^ 2) = N3.frac (10036564878438854874704928364409383441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10036564878438854874704928364409383441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082E2U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082E2LogArgument = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 = (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082E2U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082E2AtanArgument_exact : q11EdgeS002G010082E2U / q11EdgeS002G010082Y = q11EdgeS002G010082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G010082E2U = N3.frac (3168053799801836521) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3168053799801836521 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (3168053799801836521 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082E2U / q11EdgeS002G010082Y) = N3.frac (3168053799801836521) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082E2AtanArgument = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3168053799801836521 : Int) * 1273685634000000000 = (3168053799801836521 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082E2U / q11EdgeS002G010082Y) = q11EdgeS002G010082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082E2LogK : Int := -2
def q11EdgeS002G010082E2LogDown : Rat := ((793499870581 : Rat) / 1099511627776)
def q11EdgeS002G010082E2LogUp : Rat := ((396749935291 : Rat) / 549755813888)
def q11EdgeS002G010082E2LogY : Rat := ((-306011757195 : Rat) / 1893011498357)
theorem q11EdgeS002G010082E2LogK_exact : logRed q11EdgeS002G010082E2LogArgument = q11EdgeS002G010082E2LogK := by
  have hBridge1 : q11EdgeS002G010082E2LogArgument = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-24192882630520298659764913147062173839 : Int) * 11658839972696836830704928364409383441 + (4364903642527517018624762718495390686 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082E2LogArgument.num = (11658839972696836830704928364409383441 : Int) ∧ q11EdgeS002G010082E2LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-24192882630520298659764913147062173839) (4364903642527517018624762718495390686) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 11658839972696836830704928364409383441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11658839972696836830704928364409383441 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11658839972696836830704928364409383441 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11658839972696836830704928364409383441 : Int) * 4 * (16155050040471477691865380246506250000 : Int) = (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G010082E2LogArgument / pow2z (-2 : Int)) = N3.frac (11658839972696836830704928364409383441) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (11658839972696836830704928364409383441 : Int) * 3 ≤ (4 : Int) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29643680243795400275346735892796849677 rfl
  have hBridge43 : (q11EdgeS002G010082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt46 : (2 : Int) * 16155050040471477691865380246506250000 ≤ (11658839972696836830704928364409383441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2666419837147555108384024600215650323 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (123 : Int) - 125 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11658839972696836830704928364409383441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G010082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G010082E2LogDown_exact : rdn (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK) = q11EdgeS002G010082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G010082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G010082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G010082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G010082E2LogArgument = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := rfl
  have hInt11 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11658839972696836830704928364409383441 : Int) * 4 * (16155050040471477691865380246506250000 : Int) = (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK) = N3.frac (11658839972696836830704928364409383441) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16155050040471477691865380246506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (793499870581 : Int) * 16155050040471477691865380246506250000 ≤ (11658839972696836830704928364409383441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16098099577636901420171239654818807216 rfl
  have hInt19 : (11658839972696836830704928364409383441 : Int) * 1099511627776 < ((793499870581 : Int)+1) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56950462834576271694140591687442783 rfl
  have hBridge20 : (rdn (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK)) = N3.frac (793499870581) 1099511627776 := root129_rdn_cert (793499870581 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G010082E2LogDown = N3.frac (793499870581) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (793499870581 : Int) * 1099511627776 = (793499870581 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK)) = q11EdgeS002G010082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G010082E2LogUp_exact : rup (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK) = q11EdgeS002G010082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G010082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G010082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G010082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G010082E2LogArgument = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := rfl
  have hInt18 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11658839972696836830704928364409383441 : Int) * 4 * (16155050040471477691865380246506250000 : Int) = (11658839972696836830704928364409383441 : Int) * 64620200161885910767461520986025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK) = N3.frac (11658839972696836830704928364409383441) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16155050040471477691865380246506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((793499870582 : Int)-1) * 16155050040471477691865380246506250000 < (11658839972696836830704928364409383441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16098099577636901420171239654818807215 rfl
  have hInt26 : (11658839972696836830704928364409383441 : Int) * 1099511627776 ≤ (793499870582 : Int) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56950462834576271694140591687442784 rfl
  have hBridge27 : (rup (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK)) = N3.frac (793499870582) 1099511627776 := root129_rup_cert (793499870582 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G010082E2LogUp = N3.frac (396749935291) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (793499870582 : Int) * 549755813888 = (396749935291 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G010082E2LogArgument / pow2z q11EdgeS002G010082E2LogK)) = q11EdgeS002G010082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G010082E2LogY_exact : logCoordinate q11EdgeS002G010082E2LogDown = q11EdgeS002G010082E2LogY := by
  have hBridge1 : q11EdgeS002G010082E2LogDown = N3.frac (793499870581) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793499870581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306011757195 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082E2LogDown - (1 : Rat)) = N3.frac (-306011757195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793499870581 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893011498357 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082E2LogDown + (1 : Rat)) = N3.frac (1893011498357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306011757195 : Int) * 1099511627776 * (1893011498357 : Int) = (-306011757195 : Int) * 1099511627776 * (1893011498357 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082E2LogDown - (1 : Rat)) / (q11EdgeS002G010082E2LogDown + (1 : Rat))) = N3.frac (-306011757195) (1893011498357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082E2LogDown = ((q11EdgeS002G010082E2LogDown - (1 : Rat)) / (q11EdgeS002G010082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082E2LogDown = N3.frac (-306011757195) (1893011498357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt23 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306011757195 : Int) * 1893011498357 = (-306011757195 : Int) * 1893011498357 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082E2LogDown = q11EdgeS002G010082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082E2LogH0 : Rat := ((6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164 : Rat) / 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739)
def q11EdgeS002G010082E2LogH1 : Rat := ((1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371 : Rat) / 5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633)
def q11EdgeS002G010082E2LogH2 : Rat := ((515832854358135298422599660497614984679061062988246478631160784535384578464 : Rat) / 2530942047879148273904186274464093720792509730471627836218094634073859871695)
def q11EdgeS002G010082E2LogH3 : Rat := ((20598282078112386492103198516510659395515176614273 : Rat) / 141255606067782028631140863611674884932691531939611)
def q11EdgeS002G010082E2LogH4 : Rat := ((40261206621904101059106164 : Rat) / 354765760758269607156245451)
def q11EdgeS002G010082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082E2LogP1 : Rat := ((93643195541571634268025 : Rat) / 3583492532911814213699449)
def q11EdgeS002G010082E2LogP2 : Rat := ((8769048071237021601758529723489430477537400625 : Rat) / 12841418733434729875558260328334080448426502903601)
def q11EdgeS002G010082E2LogP3 : Rat := ((821161683248289999987392641260983749246046901107581831335833052515625 : Rat) / 46017128143257241343712477717528976741681995099484142476692629710433815849)
def q11EdgeS002G010082E2LogP4 : Rat := ((76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625 : Rat) / 164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201)
def q11EdgeS002G010082E2LogP5 : Rat := ((7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625 : Rat) / 590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249)
def q11EdgeS002G010082E2LogP6 : Rat := ((674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625 : Rat) / 2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801)
theorem q11EdgeS002G010082E2LogH6_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 6 0 = q11EdgeS002G010082E2LogH6 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082E2LogH5_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 5 1 = q11EdgeS002G010082E2LogH5 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3583492532911814213699449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH6)) = q11EdgeS002G010082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 5 0 q11EdgeS002G010082E2LogH6 q11EdgeS002G010082E2LogH5 q11EdgeS002G010082E2LogH6_exact hBridge32
theorem q11EdgeS002G010082E2LogH4_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 4 2 = q11EdgeS002G010082E2LogH4 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH4 = N3.frac (40261206621904101059106164) (354765760758269607156245451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39418417862029956350693939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (1 : Int) * (39418417862029956350693939 : Int) = (93643195541571634268025 : Int) * 3583492532911814213699449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH5) = N3.frac (93643195541571634268025) (39418417862029956350693939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39418417862029956350693939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354765760758269607156245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39418417862029956350693939 + (93643195541571634268025 : Int) * 9) * (354765760758269607156245451 : Int) = (40261206621904101059106164 : Int) * 9 * 39418417862029956350693939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH5)) = N3.frac (40261206621904101059106164) (354765760758269607156245451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354765760758269607156245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354765760758269607156245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40261206621904101059106164 : Int) * 354765760758269607156245451 = (40261206621904101059106164 : Int) * 354765760758269607156245451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH5)) = q11EdgeS002G010082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 4 1 q11EdgeS002G010082E2LogH5 q11EdgeS002G010082E2LogH4 q11EdgeS002G010082E2LogH5_exact hBridge32
theorem q11EdgeS002G010082E2LogH3_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 3 3 = q11EdgeS002G010082E2LogH3 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH3 = N3.frac (20598282078112386492103198516510659395515176614273) (141255606067782028631140863611674884932691531939611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH4 = N3.frac (40261206621904101059106164) (354765760758269607156245451) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354765760758269607156245451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (40261206621904101059106164 : Int) * (141255606067782028631140863611674884932691531939611 : Int) = (418909782714953830511646571985675833702100622900 : Int) * 3583492532911814213699449 * 354765760758269607156245451 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH4) = N3.frac (418909782714953830511646571985675833702100622900) (141255606067782028631140863611674884932691531939611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141255606067782028631140863611674884932691531939611 + (418909782714953830511646571985675833702100622900 : Int) * 7) * (141255606067782028631140863611674884932691531939611 : Int) = (20598282078112386492103198516510659395515176614273 : Int) * 7 * 141255606067782028631140863611674884932691531939611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH4)) = N3.frac (20598282078112386492103198516510659395515176614273) (141255606067782028631140863611674884932691531939611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20598282078112386492103198516510659395515176614273 : Int) * 141255606067782028631140863611674884932691531939611 = (20598282078112386492103198516510659395515176614273 : Int) * 141255606067782028631140863611674884932691531939611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH4)) = q11EdgeS002G010082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 3 2 q11EdgeS002G010082E2LogH4 q11EdgeS002G010082E2LogH3 q11EdgeS002G010082E2LogH4_exact hBridge32
theorem q11EdgeS002G010082E2LogH2_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 2 4 = q11EdgeS002G010082E2LogH2 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH2 = N3.frac (515832854358135298422599660497614984679061062988246478631160784535384578464) (2530942047879148273904186274464093720792509730471627836218094634073859871695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH3 = N3.frac (20598282078112386492103198516510659395515176614273) (141255606067782028631140863611674884932691531939611) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141255606067782028631140863611674884932691531939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (506188409575829654780837254892818744158501946094325567243618926814771974339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (20598282078112386492103198516510659395515176614273 : Int) * (506188409575829654780837254892818744158501946094325567243618926814771974339 : Int) = (1928888956461128728352481120959248104111823378784182277508371544122520825 : Int) * 3583492532911814213699449 * 141255606067782028631140863611674884932691531939611 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH3) = N3.frac (1928888956461128728352481120959248104111823378784182277508371544122520825) (506188409575829654780837254892818744158501946094325567243618926814771974339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (506188409575829654780837254892818744158501946094325567243618926814771974339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2530942047879148273904186274464093720792509730471627836218094634073859871695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 506188409575829654780837254892818744158501946094325567243618926814771974339 + (1928888956461128728352481120959248104111823378784182277508371544122520825 : Int) * 5) * (2530942047879148273904186274464093720792509730471627836218094634073859871695 : Int) = (515832854358135298422599660497614984679061062988246478631160784535384578464 : Int) * 5 * 506188409575829654780837254892818744158501946094325567243618926814771974339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH3)) = N3.frac (515832854358135298422599660497614984679061062988246478631160784535384578464) (2530942047879148273904186274464093720792509730471627836218094634073859871695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2530942047879148273904186274464093720792509730471627836218094634073859871695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2530942047879148273904186274464093720792509730471627836218094634073859871695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (515832854358135298422599660497614984679061062988246478631160784535384578464 : Int) * 2530942047879148273904186274464093720792509730471627836218094634073859871695 = (515832854358135298422599660497614984679061062988246478631160784535384578464 : Int) * 2530942047879148273904186274464093720792509730471627836218094634073859871695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH3)) = q11EdgeS002G010082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 2 3 q11EdgeS002G010082E2LogH3 q11EdgeS002G010082E2LogH2 q11EdgeS002G010082E2LogH3_exact hBridge32
theorem q11EdgeS002G010082E2LogH1_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 1 5 = q11EdgeS002G010082E2LogH1 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH1 = N3.frac (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371) (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH2 = N3.frac (515832854358135298422599660497614984679061062988246478631160784535384578464) (2530942047879148273904186274464093720792509730471627836218094634073859871695) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2530942047879148273904186274464093720792509730471627836218094634073859871695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (515832854358135298422599660497614984679061062988246478631160784535384578464 : Int) * (1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211 : Int) = (9660847369485181106089229592811218213695840379742593888689606411409718862752835746449228363762720 : Int) * 3583492532911814213699449 * 2530942047879148273904186274464093720792509730471627836218094634073859871695 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH2) = N3.frac (9660847369485181106089229592811218213695840379742593888689606411409718862752835746449228363762720) (1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211 + (9660847369485181106089229592811218213695840379742593888689606411409718862752835746449228363762720 : Int) * 3) * (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 : Int) = (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371 : Int) * 3 * 1813922385961492642272428157001251715379588107790542214814058167450338812035200055646036922886439211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH2)) = N3.frac (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371) (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371 : Int) * 5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 = (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371 : Int) * 5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH2)) = q11EdgeS002G010082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 1 4 q11EdgeS002G010082E2LogH2 q11EdgeS002G010082E2LogH1 q11EdgeS002G010082E2LogH2_exact hBridge32
theorem q11EdgeS002G010082E2LogH0_exact : hsum (q11EdgeS002G010082E2LogY ^ 2) 0 6 = q11EdgeS002G010082E2LogH0 := by
  have hBridge1 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt2 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge6 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge8 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082E2LogH0 = N3.frac (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164) (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082E2LogH1 = N3.frac (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371) (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633) := rfl
  have hInt19 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93643195541571634268025 : Int) * (1842904928069948185590695845779685370020675628929769996480126986684567968623458562885384607977727371 : Int) * (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) = (57525168847926721759534873261224423660785248621570059509600879573561208596468054912098115972762952679230934157408197537425 : Int) * 3583492532911814213699449 * 5441767157884477926817284471003755146138764323371626644442174502351016436105600166938110768659317633 := rfl
  have hBridge23 : ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH1) = N3.frac (57525168847926721759534873261224423660785248621570059509600879573561208596468054912098115972762952679230934157408197537425) (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 + (57525168847926721759534873261224423660785248621570059509600879573561208596468054912098115972762952679230934157408197537425 : Int) * 1) * (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) = (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164 : Int) * 1 * 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH1)) = N3.frac (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164) (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164 : Int) * 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 = (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164 : Int) * 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082E2LogY ^ 2) * q11EdgeS002G010082E2LogH1)) = q11EdgeS002G010082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 0 5 q11EdgeS002G010082E2LogH1 q11EdgeS002G010082E2LogH0 q11EdgeS002G010082E2LogH1_exact hBridge32
theorem q11EdgeS002G010082E2LogP0_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082E2LogP0 := by
  have hBridge1 : q11EdgeS002G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082E2LogP1_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082E2LogP1 := by
  have hBridge1 : q11EdgeS002G010082E2LogP1 = N3.frac (93643195541571634268025) (3583492532911814213699449) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93643195541571634268025 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP0 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93643195541571634268025 : Int) * 3583492532911814213699449 = (93643195541571634268025 : Int) * 3583492532911814213699449 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP0 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 0 q11EdgeS002G010082E2LogP0 q11EdgeS002G010082E2LogP1 q11EdgeS002G010082E2LogP0_exact hBridge19
theorem q11EdgeS002G010082E2LogP2_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082E2LogP2 := by
  have hBridge1 : q11EdgeS002G010082E2LogP2 = N3.frac (8769048071237021601758529723489430477537400625) (12841418733434729875558260328334080448426502903601) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP1 = N3.frac (93643195541571634268025) (3583492532911814213699449) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12841418733434729875558260328334080448426502903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93643195541571634268025 : Int) * (93643195541571634268025 : Int) * (12841418733434729875558260328334080448426502903601 : Int) = (8769048071237021601758529723489430477537400625 : Int) * 3583492532911814213699449 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP1 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (8769048071237021601758529723489430477537400625) (12841418733434729875558260328334080448426502903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12841418733434729875558260328334080448426502903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12841418733434729875558260328334080448426502903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8769048071237021601758529723489430477537400625 : Int) * 12841418733434729875558260328334080448426502903601 = (8769048071237021601758529723489430477537400625 : Int) * 12841418733434729875558260328334080448426502903601 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP1 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 1 q11EdgeS002G010082E2LogP1 q11EdgeS002G010082E2LogP2 q11EdgeS002G010082E2LogP1_exact hBridge19
theorem q11EdgeS002G010082E2LogP3_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082E2LogP3 := by
  have hBridge1 : q11EdgeS002G010082E2LogP3 = N3.frac (821161683248289999987392641260983749246046901107581831335833052515625) (46017128143257241343712477717528976741681995099484142476692629710433815849) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP2 = N3.frac (8769048071237021601758529723489430477537400625) (12841418733434729875558260328334080448426502903601) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (12841418733434729875558260328334080448426502903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46017128143257241343712477717528976741681995099484142476692629710433815849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8769048071237021601758529723489430477537400625 : Int) * (93643195541571634268025 : Int) * (46017128143257241343712477717528976741681995099484142476692629710433815849 : Int) = (821161683248289999987392641260983749246046901107581831335833052515625 : Int) * 12841418733434729875558260328334080448426502903601 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP2 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (821161683248289999987392641260983749246046901107581831335833052515625) (46017128143257241343712477717528976741681995099484142476692629710433815849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46017128143257241343712477717528976741681995099484142476692629710433815849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46017128143257241343712477717528976741681995099484142476692629710433815849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (821161683248289999987392641260983749246046901107581831335833052515625 : Int) * 46017128143257241343712477717528976741681995099484142476692629710433815849 = (821161683248289999987392641260983749246046901107581831335833052515625 : Int) * 46017128143257241343712477717528976741681995099484142476692629710433815849 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP2 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 2 q11EdgeS002G010082E2LogP2 q11EdgeS002G010082E2LogP3 q11EdgeS002G010082E2LogP2_exact hBridge19
theorem q11EdgeS002G010082E2LogP4_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082E2LogP4 := by
  have hBridge1 : q11EdgeS002G010082E2LogP4 = N3.frac (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625) (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP3 = N3.frac (821161683248289999987392641260983749246046901107581831335833052515625) (46017128143257241343712477717528976741681995099484142476692629710433815849) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (46017128143257241343712477717528976741681995099484142476692629710433815849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (821161683248289999987392641260983749246046901107581831335833052515625 : Int) * (93643195541571634268025 : Int) * (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 : Int) = (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625 : Int) * 46017128143257241343712477717528976741681995099484142476692629710433815849 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP3 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625) (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625 : Int) * 164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 = (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625 : Int) * 164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP3 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 3 q11EdgeS002G010082E2LogP3 q11EdgeS002G010082E2LogP4 q11EdgeS002G010082E2LogP3_exact hBridge19
theorem q11EdgeS002G010082E2LogP5_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082E2LogP5 := by
  have hBridge1 : q11EdgeS002G010082E2LogP5 = N3.frac (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625) (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP4 = N3.frac (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625) (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76896204075665728680428109798822486496386375140166059075379747878785041767756495681750390625 : Int) * (93643195541571634268025 : Int) * (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 : Int) = (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625 : Int) * 164902035087408422024766196091022883216326191617322019528550742495485346548654550513276083898767201 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP4 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625) (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625 : Int) * 590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 = (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625 : Int) * 590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP4 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 4 q11EdgeS002G010082E2LogP4 q11EdgeS002G010082E2LogP5 q11EdgeS002G010082E2LogP4_exact hBridge19
theorem q11EdgeS002G010082E2LogP6_exact : (q11EdgeS002G010082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082E2LogP6 := by
  have hBridge1 : q11EdgeS002G010082E2LogP6 = N3.frac (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625) (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801) := rfl
  have hBridge2 : q11EdgeS002G010082E2LogP5 = N3.frac (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625) (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249) := rfl
  have hBridge3 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hInt4 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge8 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge10 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge9.trans hBridge8
  have hInt11 : (590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7200806274662163495904275586012967046217425539214023825567975271400851242241472167776304470905484661020679697265625 : Int) * (93643195541571634268025 : Int) * (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 : Int) = (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625 : Int) * 590925211397690067020318242816164883221353445851229698623331559320167178608847472016160058848679163983879762656936632972249 * 3583492532911814213699449 := rfl
  have hBridge15 : (q11EdgeS002G010082E2LogP5 * (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625) (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625 : Int) * 2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 = (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625 : Int) * 2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 := rfl
  have hBridge19 : (q11EdgeS002G010082E2LogP5 * (q11EdgeS002G010082E2LogY ^ 2)) = q11EdgeS002G010082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2LogY ^ 2) 5 q11EdgeS002G010082E2LogP5 q11EdgeS002G010082E2LogP6 q11EdgeS002G010082E2LogP5_exact hBridge19
def q11EdgeS002G010082E2LogPositive : QI := ⟨((-941436143863 : Rat) / 549755813888), ((-1882872287491 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082E2LogPositive_exact : logPos q11EdgeS002G010082E2LogArgument q11EdgeS002G010082E2LogK = q11EdgeS002G010082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082E2LogArgument q11EdgeS002G010082E2LogK q11EdgeS002G010082E2LogDown q11EdgeS002G010082E2LogUp q11EdgeS002G010082E2LogY q11EdgeS002G010082E2LogH0 q11EdgeS002G010082E2LogP6 q11EdgeS002G010082E2LogPositive
    q11EdgeS002G010082E2LogDown_exact q11EdgeS002G010082E2LogUp_exact q11EdgeS002G010082E2LogY_exact q11EdgeS002G010082E2LogH0_exact q11EdgeS002G010082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2LogDown = N3.frac (793499870581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082E2LogUp = N3.frac (396749935291) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082E2LogY = N3.frac (-306011757195) (1893011498357) := rfl
  have hBridge7 : q11EdgeS002G010082E2LogH0 = N3.frac (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164) (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739) := rfl
  have hBridge8 : q11EdgeS002G010082E2LogP6 = N3.frac (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625) (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793499870581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793499870580 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893011498357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893011498356 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306011757195 : Int) * 1 < (0 : Int) * 1893011498357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306011757194 rfl
  have hBridge16 : q11EdgeS002G010082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082E2LogY) = N3.frac (306011757195) (1893011498357) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306011757195) (1893011498357))
  have hInt18 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306011757195 : Int) * (6557702494222517458983035544239038139095673152985096744366248032095400173293790247089858763308233756501908323383711160232164 : Int) * (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) = (-2006734063419066902959965044587731220061289769766355514390589276950724164906340264493720915224322203238964722409445760382976709797419980 : Int) * 1893011498357 * 6500177325374590737223500670977813715434887904363526684856647152521838964697322192177760647335470803822677389226302962694739 := rfl
  have hBridge22 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0) = N3.frac (-2006734063419066902959965044587731220061289769766355514390589276950724164906340264493720915224322203238964722409445760382976709797419980) (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2006734063419066902959965044587731220061289769766355514390589276950724164906340264493720915224322203238964722409445760382976709797419980 : Int) * (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) = (-4013468126838133805919930089175462440122579539532711028781178553901448329812680528987441830448644406477929444818891520765953419594839960 : Int) * 1 * 12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) = N3.frac (-4013468126838133805919930089175462440122579539532711028781178553901448329812680528987441830448644406477929444818891520765953419594839960) (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4008595872918520675855918532989715848712282434306898902410168710966769615573295652190762983031730516440194399679578519067375700528977383822361980072091191813957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306011757195 : Int) * (674306510035164957585082564253108753330605964515849140940203333170585917695219463663006254618280063239501201168934026380712539140869140625 : Int) * (4008595872918520675855918532989715848712282434306898902410168710966769615573295652190762983031730516440194399679578519067375700528977383822361980072091191813957 : Int) = (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 1893011498357 * 2117576082552957644203655362060041161174631037432587016461288892863391092208286751923576859645156564995609712866173965296301435839560743770843590801 := rfl
  have hBridge32 : ((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) = N3.frac (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875) (4008595872918520675855918532989715848712282434306898902410168710966769615573295652190762983031730516440194399679578519067375700528977383822361980072091191813957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893011498357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306011757195 : Int) * (-306011757195 : Int) * (3583492532911814213699449 : Int) = (93643195541571634268025 : Int) * 1893011498357 * 1893011498357 := rfl
  have hBridge37 : (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) = N3.frac (93643195541571634268025) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082E2LogY ^ 2) = (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogY) := pow_two q11EdgeS002G010082E2LogY
  have hBridge39 : (q11EdgeS002G010082E2LogY ^ 2) = N3.frac (93643195541571634268025) (3583492532911814213699449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3583492532911814213699449 - (93643195541571634268025 : Int) * 1) * (3583492532911814213699449 : Int) = (3489849337370242579431424 : Int) * 1 * 3583492532911814213699449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2)) = N3.frac (3489849337370242579431424) (3583492532911814213699449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4008595872918520675855918532989715848712282434306898902410168710966769615573295652190762983031730516440194399679578519067375700528977383822361980072091191813957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3583492532911814213699449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3903843951789267495601411898259414858561303554204926374584634979067577867155280110459985018873648306258124235440293622627252212641576591035315567293233346117632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3489849337370242579431424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 3583492532911814213699449 * (3903843951789267495601411898259414858561303554204926374584634979067577867155280110459985018873648306258124235440293622627252212641576591035315567293233346117632 : Int) = (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 4008595872918520675855918532989715848712282434306898902410168710966769615573295652190762983031730516440194399679578519067375700528977383822361980072091191813957 * (3489849337370242579431424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))) = N3.frac (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875) (3903843951789267495601411898259414858561303554204926374584634979067577867155280110459985018873648306258124235440293622627252212641576591035315567293233346117632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3903843951789267495601411898259414858561303554204926374584634979067577867155280110459985018873648306258124235440293622627252212641576591035315567293233346117632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) = (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 1 * 3903843951789267495601411898259414858561303554204926374584634979067577867155280110459985018873648306258124235440293622627252212641576591035315567293233346117632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2)))) = N3.frac (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875) (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G010082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G010082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G010082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G010082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396749935291 : Int) * 1099511627776 - (793499870581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793499870581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793499870581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793499870581 : Int) = (1 : Int) * 1099511627776 * (793499870581 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) / q11EdgeS002G010082E2LogDown) = N3.frac (1) (793499870581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4013468126838133805919930089175462440122579539532711028781178553901448329812680528987441830448644406477929444818891520765953419594839960 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 - (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823) * (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) = (-636654503979193445508130136539536663575859826025818562985699678311762623425644954460867617231853299880716625870636192499114284499474655065335758179384950315195 : Int) * 12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) = N3.frac (-636654503979193445508130136539536663575859826025818562985699678311762623425644954460867617231853299880716625870636192499114284499474655065335758179384950315195) (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-636654503979193445508130136539536663575859826025818562985699678311762623425644954460867617231853299880716625870636192499114284499474655065335758179384950315195 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) * (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Int) = (-1593872514966926228453703146168041000655298724344099162396127566899545505551015294595893171696828331649857217049574268429316635526434271899314288834288262153566987899433583863 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogK : Rat) * L2.hi)) = N3.frac (-1593872514966926228453703146168041000655298724344099162396127566899545505551015294595893171696828331649857217049574268429316635526434271899314288834288262153566987899433583863) (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4013468126838133805919930089175462440122579539532711028781178553901448329812680528987441830448644406477929444818891520765953419594839960 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 + (206345720023888729912298759206250302348134539975642813046642836404127027361635752526681995292015466120555486705018689457788330158667581362205810546875 : Int) * 12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823) * (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) = (-636654503566502005460352676714939145163359221329549483034414052218476950617390899737596112178489309296685693629525219089076905583897994748000595454973329221445 : Int) * 12304910418293550727767112259160506005759422369711535368121234567946623889726743510000010587905429845978393727914708660366396148791043823 * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) = N3.frac (-636654503566502005460352676714939145163359221329549483034414052218476950617390899737596112178489309296685693629525219089076905583897994748000595454973329221445) (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793499870581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-636654503566502005460352676714939145163359221329549483034414052218476950617390899737596112178489309296685693629525219089076905583897994748000595454973329221445 : Int) * 793499870581 + (1 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) * (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) = (-636654503564042115990597076167868227519375859015795961848819318121719282617624770190891184818394808319361123828016005151785027371306674645068213984370260125509 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 * 793499870581 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) / q11EdgeS002G010082E2LogDown)) = N3.frac (-636654503564042115990597076167868227519375859015795961848819318121719282617624770190891184818394808319361123828016005151785027371306674645068213984370260125509) (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-636654503564042115990597076167868227519375859015795961848819318121719282617624770190891184818394808319361123828016005151785027371306674645068213984370260125509 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816) * (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Int) = (-1593872514768966648260452058825083645369613481258103480635605838505872435033186916276608727707735613681958139127948255792375020725214201039932233357309832940652847404470303497 : Int) * 1951921975894633747800705949129707429280651777102463187292317489533788933577640055229992509436824153129062117720146811313626106320788295517657783646616673058816 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) / q11EdgeS002G010082E2LogDown)) + ((q11EdgeS002G010082E2LogK : Rat) * L2.lo)) = N3.frac (-1593872514768966648260452058825083645369613481258103480635605838505872435033186916276608727707735613681958139127948255792375020725214201039932233357309832940652847404470303497) (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1882872287726 : Int) * 930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 ≤ (-1593872514966926228453703146168041000655298724344099162396127566899545505551015294595893171696828331649857217049574268429316635526434271899314288834288262153566987899433583863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499555321803396583586335731912541483763574031480715905662122737438875508317394900583174816333407922131561197088606868086510539546068997916469904612358458036485218391463821312 rfl
  have hInt115 : (-1593872514966926228453703146168041000655298724344099162396127566899545505551015294595893171696828331649857217049574268429316635526434271899314288834288262153566987899433583863 : Int) * 1099511627776 < ((-1882872287726 : Int)+1) * 930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431193606216429231519439123286179176103069767873104507589905484422863141803168632832615984446327716071612496434870119424946000714621832084244294285297349963514781608536178687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogK : Rat) * L2.hi))) = N3.frac (-1882872287726) 1099511627776 := root129_rdn_cert (-1882872287726 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1882872287491 : Int)-1) * 930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 < (-1593872514768966648260452058825083645369613481258103480635605838505872435033186916276608727707735613681958139127948255792375020725214201039932233357309832940652847404470303497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363166417299267542772012095327646212034286584904858205831954326425546854548314143290560556148066663085397019743012790769134899945641796726636160491716482181519942960784867327 rfl
  have hInt119 : (-1593872514768966648260452058825083645369613481258103480635605838505872435033186916276608727707735613681958139127948255792375020725214201039932233357309832940652847404470303497 : Int) * 1099511627776 ≤ (-1882872287491 : Int) * 930748928019825815105774855198720659866643799353820413252028221861738650120563533415790800779735638203173693523476987511456540260690830000714198897655808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 567582510720558272333762759871074447832357214448962207420073895436191795572249390125230244631668975117776673780464196742321640315049033274078038405939325818480057039215132672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) / q11EdgeS002G010082E2LogDown)) + ((q11EdgeS002G010082E2LogK : Rat) * L2.lo))) = N3.frac (-1882872287491) 1099511627776 := root129_rup_cert (-1882872287491 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082E2LogPositive.lo = N3.frac (-941436143863) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G010082E2LogPositive.hi = N3.frac (-1882872287491) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1882872287726 : Int) * 549755813888 = (-941436143863 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogK : Rat) * L2.hi))) = q11EdgeS002G010082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1882872287491 : Int) * 1099511627776 = (-1882872287491 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082E2LogY * q11EdgeS002G010082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082E2LogY) * q11EdgeS002G010082E2LogP6) / ((1 : Rat) - (q11EdgeS002G010082E2LogY ^ 2))))) + ((q11EdgeS002G010082E2LogUp - q11EdgeS002G010082E2LogDown) / q11EdgeS002G010082E2LogDown)) + ((q11EdgeS002G010082E2LogK : Rat) * L2.lo))) = q11EdgeS002G010082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082E2LogValue : QI := ⟨((-941436143863 : Rat) / 549755813888), ((-1882872287491 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082E2LogValue_exact : logI q11EdgeS002G010082E2LogArgument = q11EdgeS002G010082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082E2LogArgument q11EdgeS002G010082E2LogK q11EdgeS002G010082E2LogPositive q11EdgeS002G010082E2LogValue q11EdgeS002G010082E2LogK_exact q11EdgeS002G010082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2LogArgument = N3.frac (11658839972696836830704928364409383441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (11658839972696836830704928364409383441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11658839972696836830704928364409383440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082E2LogPositive.lo = N3.frac (-941436143863) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G010082E2LogPositive.hi = N3.frac (-1882872287491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082E2LogValue.lo = N3.frac (-941436143863) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G010082E2LogValue.hi = N3.frac (-1882872287491) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-941436143863 : Int) * 549755813888 = (-941436143863 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G010082E2LogPositive.lo = q11EdgeS002G010082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1882872287491 : Int) * 1099511627776 = (-1882872287491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082E2LogPositive.hi = q11EdgeS002G010082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082E2AtanMagnitude : Rat := ((3168053799801836521 : Rat) / 1273685634000000000)
def q11EdgeS002G010082E2AtanReduced : Rat := ((1273685634000000000 : Rat) / 3168053799801836521)
def q11EdgeS002G010082E2AtanRatio : Rat := ((-620682531801836521 : Rat) / 7609793233603673042)
def q11EdgeS002G010082E2AtanDown : Rat := ((-44840092229 : Rat) / 549755813888)
def q11EdgeS002G010082E2AtanUp : Rat := ((-89680184457 : Rat) / 1099511627776)
def q11EdgeS002G010082E2AtanIndex : Nat := 2
theorem q11EdgeS002G010082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082E2AtanArgument = q11EdgeS002G010082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082E2AtanArgument = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (3168053799801836521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3168053799801836521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082E2AtanMagnitude = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3168053799801836521 : Int) * 1273685634000000000 = (3168053799801836521 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082E2AtanArgument = q11EdgeS002G010082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082E2AtanMagnitude = q11EdgeS002G010082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G010082E2AtanMagnitude = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (3168053799801836521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894368165801836520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (3168053799801836521 : Int) = (1273685634000000000 : Int) * 1 * (3168053799801836521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082E2AtanMagnitude) = N3.frac (1273685634000000000) (3168053799801836521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082E2AtanReduced = N3.frac (1273685634000000000) (3168053799801836521) := rfl
  have hInt14 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 3168053799801836521 = (1273685634000000000 : Int) * 3168053799801836521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082E2AtanMagnitude) = q11EdgeS002G010082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082E2AtanIndex_exact : atIdx q11EdgeS002G010082E2AtanReduced = q11EdgeS002G010082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G010082E2AtanReduced = N3.frac (1273685634000000000) (3168053799801836521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3168053799801836521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3168053799801836520 rfl
  have hInt12 : (1 : Int) * 3168053799801836521 ≤ (1273685634000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7021431272198163479 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G010082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3168053799801836521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3168053799801836520 rfl
  have hInt24 : (3 : Int) * 3168053799801836521 ≤ (1273685634000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685323672594490437 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G010082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3168053799801836521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3168053799801836520 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1273685634000000000 : Int) * 8 < (5 : Int) * 3168053799801836521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5650783927009182604 rfl
  have hBridge37 : q11EdgeS002G010082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G010082E2AtanIndex]
theorem q11EdgeS002G010082E2AtanRatio_exact : (q11EdgeS002G010082E2AtanReduced - (q11EdgeS002G010082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082E2AtanReduced * ((q11EdgeS002G010082E2AtanIndex : Rat) / 4)) = q11EdgeS002G010082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G010082E2AtanReduced = N3.frac (1273685634000000000) (3168053799801836521) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G010082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G010082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6336107599603673042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 2 - (1 : Int) * 3168053799801836521) * (6336107599603673042 : Int) = (-620682531801836521 : Int) * 3168053799801836521 * 2 := rfl
  have hBridge16 : (q11EdgeS002G010082E2AtanReduced - ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-620682531801836521) (6336107599603673042) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (1 : Int) * (3168053799801836521 : Int) = (636842817000000000 : Int) * 3168053799801836521 * 2 := rfl
  have hBridge22 : (q11EdgeS002G010082E2AtanReduced * ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (636842817000000000) (3168053799801836521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3168053799801836521 + (636842817000000000 : Int) * 1) * (3168053799801836521 : Int) = (3804896616801836521 : Int) * 1 * 3168053799801836521 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082E2AtanReduced * ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3804896616801836521) (3168053799801836521) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6336107599603673042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3168053799801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7609793233603673042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3804896616801836521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-620682531801836521 : Int) * 3168053799801836521 * (7609793233603673042 : Int) = (-620682531801836521 : Int) * 6336107599603673042 * (3804896616801836521 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082E2AtanReduced - ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082E2AtanReduced * ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-620682531801836521) (7609793233603673042) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082E2AtanRatio = N3.frac (-620682531801836521) (7609793233603673042) := rfl
  have hInt35 : (7609793233603673042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7609793233603673042 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-620682531801836521 : Int) * 7609793233603673042 = (-620682531801836521 : Int) * 7609793233603673042 := rfl
  have hBridge38 : ((q11EdgeS002G010082E2AtanReduced - ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082E2AtanReduced * ((q11EdgeS002G010082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082E2AtanDown_exact : rdn q11EdgeS002G010082E2AtanRatio = q11EdgeS002G010082E2AtanDown := by
  have hBridge1 : q11EdgeS002G010082E2AtanRatio = N3.frac (-620682531801836521) (7609793233603673042) := rfl
  have hInt2 : 0 < (7609793233603673042 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89680184458 : Int) * 7609793233603673042 ≤ (-620682531801836521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3251523001927173940 rfl
  have hInt4 : (-620682531801836521 : Int) * 1099511627776 < ((-89680184458 : Int)+1) * 7609793233603673042 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4358270231676499101 rfl
  have hBridge5 : (rdn q11EdgeS002G010082E2AtanRatio) = N3.frac (-89680184458) 1099511627776 := root129_rdn_cert (-89680184458 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89680184458 : Int) * 549755813888 = (-44840092229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082E2AtanRatio) = q11EdgeS002G010082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082E2AtanUp_exact : rup q11EdgeS002G010082E2AtanRatio = q11EdgeS002G010082E2AtanUp := by
  have hBridge1 : q11EdgeS002G010082E2AtanRatio = N3.frac (-620682531801836521) (7609793233603673042) := rfl
  have hInt2 : 0 < (7609793233603673042 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89680184457 : Int)-1) * 7609793233603673042 < (-620682531801836521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3251523001927173939 rfl
  have hInt4 : (-620682531801836521 : Int) * 1099511627776 ≤ (-89680184457 : Int) * 7609793233603673042 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4358270231676499102 rfl
  have hBridge5 : (rup q11EdgeS002G010082E2AtanRatio) = N3.frac (-89680184457) 1099511627776 := root129_rup_cert (-89680184457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082E2AtanUp = N3.frac (-89680184457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89680184457 : Int) * 1099511627776 = (-89680184457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082E2AtanRatio) = q11EdgeS002G010082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082E2AtanH0 : Rat := ((8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G010082E2AtanH1 : Rat := ((9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G010082E2AtanH2 : Rat := ((19041197485390703754766666466226870884837261687192486307349126294517591917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G010082E2AtanH3 : Rat := ((8996504954233482558730253422937635061392415921359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G010082E2AtanH4 : Rat := ((3306450299100283194746015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G010082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082E2AtanP1 : Rat := ((2010633871105226188441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082E2AtanP2 : Rat := ((4042648563635587318202479120955820842010481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082E2AtanP3 : Rat := ((8128286131020603262513815647962963176929078071559181163003050121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082E2AtanP4 : Rat := ((16343007409064877286588523161798924073797855416524534620209391929335064880490113851361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082E2AtanP5 : Rat := ((32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082E2AtanP6 : Rat := ((66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082E2AtanH6_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 6 0 = q11EdgeS002G010082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082E2AtanH5_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 5 1 = q11EdgeS002G010082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2010633871105226188441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH6)) = q11EdgeS002G010082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 5 0 q11EdgeS002G010082E2AtanH6 q11EdgeS002G010082E2AtanH5 q11EdgeS002G010082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce53fac29e79aac7 : q11EdgeS002G010082E2AtanH4 = N3.frac (3306450299100283194746015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanH4_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 4 2 = q11EdgeS002G010082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH4 = N3.frac (3306450299100283194746015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce53fac29e79aac7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2010633871105226188441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2010633871105226188441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH5) = N3.frac (-2010633871105226188441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2010633871105226188441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306450299100283194746015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH5)) = N3.frac (3306450299100283194746015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306450299100283194746015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306450299100283194746015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH5)) = q11EdgeS002G010082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 4 1 q11EdgeS002G010082E2AtanH5 q11EdgeS002G010082E2AtanH4 q11EdgeS002G010082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7824aa525ec3fb27 : q11EdgeS002G010082E2AtanH3 = N3.frac (8996504954233482558730253422937635061392415921359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanH3_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 3 3 = q11EdgeS002G010082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH3 = N3.frac (8996504954233482558730253422937635061392415921359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7824aa525ec3fb27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH4 = N3.frac (3306450299100283194746015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce53fac29e79aac7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2010633871105226188441 : Int) * (3306450299100283194746015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6648060964497035379292354213480874675523812615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH4) = N3.frac (-6648060964497035379292354213480874675523812615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6648060964497035379292354213480874675523812615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996504954233482558730253422937635061392415921359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH4)) = N3.frac (8996504954233482558730253422937635061392415921359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996504954233482558730253422937635061392415921359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996504954233482558730253422937635061392415921359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH4)) = q11EdgeS002G010082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 3 2 q11EdgeS002G010082E2AtanH4 q11EdgeS002G010082E2AtanH3 q11EdgeS002G010082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6bd13cf397c09a6c : q11EdgeS002G010082E2AtanH2 = N3.frac (19041197485390703754766666466226870884837261687192486307349126294517591917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanH2_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 2 4 = q11EdgeS002G010082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH2 = N3.frac (19041197485390703754766666466226870884837261687192486307349126294517591917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bd13cf397c09a6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH3 = N3.frac (8996504954233482558730253422937635061392415921359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7824aa525ec3fb27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2010633871105226188441 : Int) * (8996504954233482558730253422937635061392415921359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-18088677582547812800495356801008733871442476732765044712278170770811319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH3) = N3.frac (-18088677582547812800495356801008733871442476732765044712278170770811319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-18088677582547812800495356801008733871442476732765044712278170770811319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19041197485390703754766666466226870884837261687192486307349126294517591917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH3)) = N3.frac (19041197485390703754766666466226870884837261687192486307349126294517591917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19041197485390703754766666466226870884837261687192486307349126294517591917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19041197485390703754766666466226870884837261687192486307349126294517591917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH3)) = q11EdgeS002G010082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 2 3 q11EdgeS002G010082E2AtanH3 q11EdgeS002G010082E2AtanH2 q11EdgeS002G010082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_957452bf97b0f113 : q11EdgeS002G010082E2AtanH1 = N3.frac (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanH1_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 1 5 = q11EdgeS002G010082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH1 = N3.frac (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_957452bf97b0f113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH2 = N3.frac (19041197485390703754766666466226870884837261687192486307349126294517591917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6bd13cf397c09a6c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2010633871105226188441 : Int) * (19041197485390703754766666466226870884837261687192486307349126294517591917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-38284876610530209272600754836564307668958122949145481974174815710430223320319636899247780431397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH2) = N3.frac (-38284876610530209272600754836564307668958122949145481974174815710430223320319636899247780431397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-38284876610530209272600754836564307668958122949145481974174815710430223320319636899247780431397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH2)) = N3.frac (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH2)) = q11EdgeS002G010082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 1 4 q11EdgeS002G010082E2AtanH2 q11EdgeS002G010082E2AtanH1 q11EdgeS002G010082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_581eeaa657abbdb1 : q11EdgeS002G010082E2AtanH0 = N3.frac (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanH0_exact : hsum (-q11EdgeS002G010082E2AtanDown ^ 2) 0 6 = q11EdgeS002G010082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge8 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (-2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082E2AtanH0 = N3.frac (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_581eeaa657abbdb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082E2AtanH1 = N3.frac (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_957452bf97b0f113
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2010633871105226188441 : Int) * (9598687883110763326533063583545594646886212671277159007435329313331225180104054719649663197739483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19299446975949822928966567205546531033724907369007894197434826281278443671490770358016055505035206038976210483383916003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH1) = N3.frac (-19299446975949822928966567205546531033724907369007894197434826281278443671490770358016055505035206038976210483383916003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19299446975949822928966567205546531033724907369007894197434826281278443671490770358016055505035206038976210483383916003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH1)) = N3.frac (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082E2AtanDown ^ 2)) * q11EdgeS002G010082E2AtanH1)) = q11EdgeS002G010082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082E2AtanDown ^ 2) 0 5 q11EdgeS002G010082E2AtanH1 q11EdgeS002G010082E2AtanH0 q11EdgeS002G010082E2AtanH1_exact hBridge33
theorem q11EdgeS002G010082E2AtanP0_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_553dbac48c033624 : q11EdgeS002G010082E2AtanP1 = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP1_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP1 = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_553dbac48c033624
  have hBridge2 : q11EdgeS002G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP0 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2010633871105226188441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2010633871105226188441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP0 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 0 q11EdgeS002G010082E2AtanP0 q11EdgeS002G010082E2AtanP1 q11EdgeS002G010082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_677f4bbd35ef051d : q11EdgeS002G010082E2AtanP2 = N3.frac (4042648563635587318202479120955820842010481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP2_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP2 = N3.frac (4042648563635587318202479120955820842010481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_677f4bbd35ef051d
  have hBridge2 : q11EdgeS002G010082E2AtanP1 = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_553dbac48c033624
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2010633871105226188441 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4042648563635587318202479120955820842010481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP1 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (4042648563635587318202479120955820842010481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4042648563635587318202479120955820842010481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4042648563635587318202479120955820842010481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP1 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 1 q11EdgeS002G010082E2AtanP1 q11EdgeS002G010082E2AtanP2 q11EdgeS002G010082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00cfbd236f5916bb : q11EdgeS002G010082E2AtanP3 = N3.frac (8128286131020603262513815647962963176929078071559181163003050121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP3_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP3 = N3.frac (8128286131020603262513815647962963176929078071559181163003050121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00cfbd236f5916bb
  have hBridge2 : q11EdgeS002G010082E2AtanP2 = N3.frac (4042648563635587318202479120955820842010481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_677f4bbd35ef051d
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4042648563635587318202479120955820842010481 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8128286131020603262513815647962963176929078071559181163003050121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP2 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (8128286131020603262513815647962963176929078071559181163003050121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8128286131020603262513815647962963176929078071559181163003050121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8128286131020603262513815647962963176929078071559181163003050121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP2 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 2 q11EdgeS002G010082E2AtanP2 q11EdgeS002G010082E2AtanP3 q11EdgeS002G010082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93fcc26ede283158 : q11EdgeS002G010082E2AtanP4 = N3.frac (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP4_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP4 = N3.frac (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93fcc26ede283158
  have hBridge2 : q11EdgeS002G010082E2AtanP3 = N3.frac (8128286131020603262513815647962963176929078071559181163003050121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00cfbd236f5916bb
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8128286131020603262513815647962963176929078071559181163003050121 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP3 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP3 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 3 q11EdgeS002G010082E2AtanP3 q11EdgeS002G010082E2AtanP4 q11EdgeS002G010082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9dbaa562dc82f10 : q11EdgeS002G010082E2AtanP5 = N3.frac (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP5_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP5 = N3.frac (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9dbaa562dc82f10
  have hBridge2 : q11EdgeS002G010082E2AtanP4 = N3.frac (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93fcc26ede283158
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16343007409064877286588523161798924073797855416524534620209391929335064880490113851361 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP4 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP4 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 4 q11EdgeS002G010082E2AtanP4 q11EdgeS002G010082E2AtanP5 q11EdgeS002G010082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d6f03d17bebdf2f : q11EdgeS002G010082E2AtanP6 = N3.frac (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanP6_exact : (q11EdgeS002G010082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G010082E2AtanP6 = N3.frac (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d6f03d17bebdf2f
  have hBridge2 : q11EdgeS002G010082E2AtanP5 = N3.frac (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9dbaa562dc82f10
  have hBridge3 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44840092229 : Int) * (-44840092229 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2010633871105226188441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082E2AtanDown ^ 2) = (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanDown) := pow_two q11EdgeS002G010082E2AtanDown
  have hBridge10 : (q11EdgeS002G010082E2AtanDown ^ 2) = N3.frac (2010633871105226188441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32859804252389507086192378657934034734386618424765546934506007750681101798730226083136099912991856850318201 : Int) * (2010633871105226188441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082E2AtanP5 * (q11EdgeS002G010082E2AtanDown ^ 2)) = N3.frac (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082E2AtanP5 * (q11EdgeS002G010082E2AtanDown ^ 2)) = q11EdgeS002G010082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082E2AtanDown ^ 2) 5 q11EdgeS002G010082E2AtanP5 q11EdgeS002G010082E2AtanP6 q11EdgeS002G010082E2AtanP5_exact hBridge19
def q11EdgeS002G010082E2AtanSeries : QI := ⟨((-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501 : Rat) / (45045 * 2 ^ 507)), ((-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G010082E2AtanShifted : QI := ⟨((688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G010082E2AtanPositive : QI := ⟨((427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Rat) / (859165191650390625 * 2 ^ 507)), ((2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G010082E2AtanValue : QI := ⟨((1306804993721 : Rat) / 1099511627776), ((1306804993723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_db0efabebf51b7be : q11EdgeS002G010082E2AtanSeries.lo = N3.frac (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26d4fe62a2506aa6 : q11EdgeS002G010082E2AtanSeries.hi = N3.frac (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanSeries_exact : atser q11EdgeS002G010082E2AtanRatio = q11EdgeS002G010082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082E2AtanRatio q11EdgeS002G010082E2AtanDown q11EdgeS002G010082E2AtanUp q11EdgeS002G010082E2AtanH0 q11EdgeS002G010082E2AtanP6 q11EdgeS002G010082E2AtanSeries
    q11EdgeS002G010082E2AtanDown_exact q11EdgeS002G010082E2AtanUp_exact q11EdgeS002G010082E2AtanH0_exact q11EdgeS002G010082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2AtanDown = N3.frac (-44840092229) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082E2AtanUp = N3.frac (-89680184457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082E2AtanH0 = N3.frac (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_581eeaa657abbdb1
  have hBridge7 : q11EdgeS002G010082E2AtanP6 = N3.frac (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d6f03d17bebdf2f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-44840092229 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44840092228 rfl
  have hBridge11 : q11EdgeS002G010082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-44840092229 : Int) * (8718489447136489887186033365402301266380758073249409558886778719044252816375730654829211629178243686466301612647055600157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-390937870907163426492747541385310446473356689035439862340277364330658775018680764079804413695711794381385923411625405936330826879953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) = N3.frac (-390937870907163426492747541385310446473356689035439862340277364330658775018680764079804413695711794381385923411625405936330826879953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G010082E2AtanDown) = N3.frac (44840092229) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44840092229) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44840092229 : Int) * (66069035427741887586889224348882477186486016832694279593271139859482705652945793518211795212248192912127436891416150749238114641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) = N3.frac (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat)) = N3.frac (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-390937870907163426492747541385310446473356689035439862340277364330658775018680764079804413695711794381385923411625405936330826879953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) - (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat))) = N3.frac (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-390937870907163426492747541385310446473356689035439862340277364330658775018680764079804413695711794381385923411625405936330826879953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2962541642061014704602663071010162750124021427196857959522990519103162621708549046894207288472869600618378362812477258016004511984515224789 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1535998379515721812507324541090283815718810395455898681055386014106929935326323417186606981521853537865845477705297181165576582746249268945498543197445097731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) + (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat))) = N3.frac (-1535998379515721812507324541090283815718810395455898681055386014106929935326323417186606981521853537865845477705297181165576582746249268945498543197445097731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-89680184457 : Int) * 549755813888 - (-44840092229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G010082E2AtanUp - q11EdgeS002G010082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1535998379515721812507324541090283815718810395455898681055386014106929935326323417186606981521853537865845477705297181165576582746249268945498543197445097731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) + (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G010082E2AtanUp - q11EdgeS002G010082E2AtanDown)) = N3.frac (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G010082E2AtanSeries.lo = N3.frac (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db0efabebf51b7be
  have hBridge53 : q11EdgeS002G010082E2AtanSeries.hi = N3.frac (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d4fe62a2506aa6
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) - (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat))) = q11EdgeS002G010082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G010082E2AtanDown * q11EdgeS002G010082E2AtanH0) + (((-q11EdgeS002G010082E2AtanDown) * q11EdgeS002G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G010082E2AtanUp - q11EdgeS002G010082E2AtanDown)) = q11EdgeS002G010082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e4c9524243bff704 : q11EdgeS002G010082E2AtanShifted.lo = N3.frac (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6580c69dbbe04988 : q11EdgeS002G010082E2AtanShifted.hi = N3.frac (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanShifted_exact : atanS q11EdgeS002G010082E2AtanReduced = q11EdgeS002G010082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082E2AtanReduced q11EdgeS002G010082E2AtanRatio q11EdgeS002G010082E2AtanIndex q11EdgeS002G010082E2AtanSeries q11EdgeS002G010082E2AtanShifted
    q11EdgeS002G010082E2AtanIndex_exact q11EdgeS002G010082E2AtanRatio_exact q11EdgeS002G010082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G010082E2AtanSeries.lo = N3.frac (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db0efabebf51b7be
  have hBridge9 : q11EdgeS002G010082E2AtanSeries.hi = N3.frac (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d4fe62a2506aa6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1535998379515742342920904023922186712173892495883757040523876488332589429650620802103575421766748514722354594691629466527630873213647319856766595887952885501 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G010082E2AtanSeries.lo) = N3.frac (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1535998379498556387281618502264284786517634470621615770491867505135927649529652900832220220980066527561585834658313000976079053287225165666143862922588915971 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G010082E2AtanSeries.hi) = N3.frac (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G010082E2AtanShifted.lo = N3.frac (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c9524243bff704
  have hBridge21 : q11EdgeS002G010082E2AtanShifted.hi = N3.frac (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6580c69dbbe04988
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G010082E2AtanSeries.lo) = q11EdgeS002G010082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G010082E2AtanSeries.hi) = q11EdgeS002G010082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G010082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_74dfe0ebdc3078f5 : q11EdgeS002G010082E2AtanPositive.lo = N3.frac (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_873e33df4c9ab897 : q11EdgeS002G010082E2AtanPositive.hi = N3.frac (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082E2AtanPositive_exact : atanP q11EdgeS002G010082E2AtanMagnitude = q11EdgeS002G010082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082E2AtanMagnitude q11EdgeS002G010082E2AtanReduced q11EdgeS002G010082E2AtanShifted q11EdgeS002G010082E2AtanPositive
    q11EdgeS002G010082E2AtanReduced_exact q11EdgeS002G010082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2AtanMagnitude = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (3168053799801836521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894368165801836520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082E2AtanShifted.lo = N3.frac (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c9524243bff704
  have hBridge24 : q11EdgeS002G010082E2AtanShifted.hi = N3.frac (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6580c69dbbe04988
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (137609367525418325222021778657980868947425960917443529940274645751812087002684811750729083948480220837493852353804175407505016040650081312629316013547134800533026129585993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082E2AtanShifted.hi) = N3.frac (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (688046837625452645658700592290331096388444990716928613129880689425711680000761258602786620267242393371817127503040588464766775956891775911134247394236950620301700673256339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082E2AtanShifted.lo) = N3.frac (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082E2AtanPositive.lo = N3.frac (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74dfe0ebdc3078f5
  have hBridge46 : q11EdgeS002G010082E2AtanPositive.hi = N3.frac (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_873e33df4c9ab897
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082E2AtanShifted.hi) = q11EdgeS002G010082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082E2AtanShifted.lo) = q11EdgeS002G010082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082E2AtanValue_exact : atanI q11EdgeS002G010082E2AtanArgument = q11EdgeS002G010082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082E2AtanArgument q11EdgeS002G010082E2AtanMagnitude q11EdgeS002G010082E2AtanPositive q11EdgeS002G010082E2AtanValue
    q11EdgeS002G010082E2AtanMagnitude_exact q11EdgeS002G010082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2AtanArgument = N3.frac (3168053799801836521) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (3168053799801836521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3168053799801836521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082E2AtanPositive.lo = N3.frac (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74dfe0ebdc3078f5
  have hBridge10 : q11EdgeS002G010082E2AtanPositive.hi = N3.frac (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_873e33df4c9ab897
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1306804993721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 329435424512977885606445981209374282754146205345057747316145979074034771571739098043192465744949421643599118757288435393204238042902784465591410642906553553964986875772928 rfl
  have hInt13 : (427853839956527400607396400733264210567452769891441395789407539957968605238152630939910709696536560204661343593409034905244720664909784297895678419524519109220023668562103 : Int) * 1099511627776 < ((1306804993721 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30549633916420821753769179663670648426514539195981933939407877556556895564609938394104656591037767709090555770362793607308924362149480012160502260568646446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS002G010082E2AtanPositive.lo) = N3.frac (1306804993721) 1099511627776 := root129_rdn_cert (1306804993721 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1306804993723 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1649329904334074134089170342451501572988391867449501269591522266610685816858296649571122661679688335646088303838354939190822455058729826186920330954720816577758799956279295 rfl
  have hInt17 : (2139269199784275983497389931126629268869954042349322138798046757736717773234814801266177139636250237749891280291425142832799149434098832866503553831247625540407346140071021 : Int) * 1099511627776 ≤ (1306804993723 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150595387812919402711905461913723082914911855255697136686247016542272518823448532615362950000247611117360068799901205811743356966531496201839233562655183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS002G010082E2AtanPositive.hi) = N3.frac (1306804993723) 1099511627776 := root129_rup_cert (1306804993723 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082E2AtanValue.lo = N3.frac (1306804993721) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082E2AtanValue.hi = N3.frac (1306804993723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1306804993721 : Int) * 1099511627776 = (1306804993721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082E2AtanPositive.lo) = q11EdgeS002G010082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1306804993723 : Int) * 1099511627776 = (1306804993723 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082E2AtanPositive.hi) = q11EdgeS002G010082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082E2 : EV := ⟨⟨((-597284645489 : Rat) / 1099511627776), ((-597284645441 : Rat) / 1099511627776)⟩, ⟨((-941436143863 : Rat) / 1099511627776), ((-1882872287491 : Rat) / 2199023255552)⟩, ⟨((1306804993721 : Rat) / 1099511627776), ((1306804993723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082E2AtU_exact : edge q11EdgeS002G010082E2U q11EdgeS002G010082Y = q11EdgeS002G010082E2 := by
  refine q11Edge082_exact q11EdgeS002G010082E2U q11EdgeS002G010082Y q11EdgeS002G010082E2LogArgument q11EdgeS002G010082E2AtanArgument q11EdgeS002G010082E2LogValue q11EdgeS002G010082E2AtanValue q11EdgeS002G010082E2
    q11EdgeS002G010082E2LogArgument_exact q11EdgeS002G010082E2AtanArgument_exact q11EdgeS002G010082E2LogValue_exact q11EdgeS002G010082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082E2U = N3.frac (3168053799801836521) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (3168053799801836521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3168053799801836521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082E2LogValue.lo = N3.frac (-941436143863) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G010082E2LogValue.hi = N3.frac (-1882872287491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-941436143863 : Int) * (1099511627776 : Int) = (-941436143863 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) = N3.frac (-941436143863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1882872287491 : Int) * (2199023255552 : Int) = (-1882872287491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) = N3.frac (-1882872287491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082E2AtanValue.lo = N3.frac (1306804993721) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082E2AtanValue.hi = N3.frac (1306804993723) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-941436143863 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2040947771639 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2040947771639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3168053799801836521 : Int) * (-2040947771639 : Int) * (8838610096863042275398123520000 : Int) = (-6465832343138024867314718227919 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6465832343138024867314718227919) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1306804993721 : Int) * (13810328276348503555309568 : Int) = (2600716792096715475178125 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.lo) = N3.frac (2600716792096715475178125) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6465832343138024867314718227919 : Int) * 13810328276348503555309568 + (2600716792096715475178125 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (-4801373596196126963200718227919 : Int) * 8838610096863042275398123520000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.lo)) = N3.frac (-4801373596196126963200718227919) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1882872287491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4081895543043 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4081895543043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3168053799801836521 : Int) * (-4081895543043 : Int) * (17677220193726084550796247040000 : Int) = (-12931664685531557091676004873403 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) - (1 : Rat))) = N3.frac (-12931664685531557091676004873403) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1306804993723 : Int) * (13810328276348503555309568 : Int) = (2600716792100695742784375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.hi) = N3.frac (2600716792100695742784375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12931664685531557091676004873403 : Int) * 13810328276348503555309568 + (2600716792100695742784375 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-9602747191642666540912004873403 : Int) * 17677220193726084550796247040000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.hi)) = N3.frac (-9602747191642666540912004873403) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-597284645489 : Int) * 8838610096863042275398123520000 ≤ (-4801373596196126963200718227919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6027677391602763187498942201856 rfl
  have hInt80 : (-4801373596196126963200718227919 : Int) * 1099511627776 < ((-597284645489 : Int)+1) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2810932705260279087899181318143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.lo))) = N3.frac (-597284645489) 1099511627776 := root129_rdn_cert (-597284645489 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-597284645441 : Int)-1) * 17677220193726084550796247040000 < (-9602747191642666540912004873403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5406052057920474135664653238271 rfl
  have hInt84 : (-9602747191642666540912004873403 : Int) * 1099511627776 ≤ (-597284645441 : Int) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12271168135805610415131593801728 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.hi))) = N3.frac (-597284645441) 1099511627776 := root129_rup_cert (-597284645441 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082E2.g.lo = N3.frac (-597284645489) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-597284645489 : Int) * 1099511627776 = (-597284645489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.lo))) = q11EdgeS002G010082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082E2.g.hi = N3.frac (-597284645441) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-597284645441 : Int) * 1099511627776 = (-597284645441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082E2AtanValue.hi))) = q11EdgeS002G010082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082E2.l.lo = N3.frac (-941436143863) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-941436143863 : Int) * 1099511627776 = (-941436143863 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.lo) = q11EdgeS002G010082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082E2.l.hi = N3.frac (-1882872287491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1882872287491 : Int) * 2199023255552 = (-1882872287491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082E2LogValue.hi) = q11EdgeS002G010082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082E2.a.lo = N3.frac (1306804993721) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1306804993721 : Int) * 1099511627776 = (1306804993721 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082E2AtanValue.lo = q11EdgeS002G010082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082E2.a.hi = N3.frac (1306804993723) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1306804993723 : Int) * 1099511627776 = (1306804993723 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082E2AtanValue.hi = q11EdgeS002G010082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082E2_exact : edge (q11EdgeS002G010082X - 2) q11EdgeS002G010082Y = q11EdgeS002G010082E2 := by
  rw [q11EdgeS002G010082E2U_exact]
  exact q11EdgeS002G010082E2AtU_exact

end Li2Lean.P0.Q11Data
end
