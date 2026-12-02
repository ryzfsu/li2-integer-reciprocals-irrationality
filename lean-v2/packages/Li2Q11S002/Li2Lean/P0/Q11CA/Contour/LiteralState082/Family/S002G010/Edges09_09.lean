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
def q11EdgeS002G010082F00U : Rat := ((23264726435135949021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082F00LogArgument : Rat := ((542869771195971424746360622406310858441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082F00AtanArgument : Rat := ((7754908811711983007 : Rat) / 424561878000000000)
theorem q11EdgeS002G010082F00U_exact : q11EdgeS002G010082X + frequencyEdge 0 = q11EdgeS002G010082F00U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 2 + (1 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (23264726435135949021 : Int) * 8038669054133645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G010082X + frequencyEdge 0) = N3.frac (23264726435135949021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082F00U = N3.frac (23264726435135949021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23264726435135949021 : Int) * 8038669054133645000 = (23264726435135949021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X + frequencyEdge 0) = q11EdgeS002G010082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082F00LogArgument_exact : q11EdgeS002G010082F00U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082F00LogArgument := by
  have hBridge1 : q11EdgeS002G010082F00U = N3.frac (23264726435135949021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23264726435135949021 : Int) * (23264726435135949021 : Int) * (64620200161885910767461520986025000000 : Int) = (541247496101713442790360622406310858441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082F00U * q11EdgeS002G010082F00U) = N3.frac (541247496101713442790360622406310858441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00U ^ 2) = (q11EdgeS002G010082F00U * q11EdgeS002G010082F00U) := pow_two q11EdgeS002G010082F00U
  have hBridge8 : (q11EdgeS002G010082F00U ^ 2) = N3.frac (541247496101713442790360622406310858441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((541247496101713442790360622406310858441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082F00U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082F00LogArgument = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 = (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082F00U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082F00AtanArgument_exact : q11EdgeS002G010082F00U / q11EdgeS002G010082Y = q11EdgeS002G010082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G010082F00U = N3.frac (23264726435135949021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23264726435135949021 : Int) * 1607733810826729 * (424561878000000000 : Int) = (7754908811711983007 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082F00U / q11EdgeS002G010082Y) = N3.frac (7754908811711983007) (424561878000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082F00AtanArgument = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hInt10 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7754908811711983007 : Int) * 424561878000000000 = (7754908811711983007 : Int) * 424561878000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082F00U / q11EdgeS002G010082Y) = q11EdgeS002G010082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082F00LogK : Int := 3
def q11EdgeS002G010082F00LogDown : Rat := ((1154615012609 : Rat) / 1099511627776)
def q11EdgeS002G010082F00LogUp : Rat := ((577307506305 : Rat) / 549755813888)
def q11EdgeS002G010082F00LogY : Rat := ((55103384833 : Rat) / 2254126640385)
theorem q11EdgeS002G010082F00LogK_exact : logRed q11EdgeS002G010082F00LogArgument = q11EdgeS002G010082F00LogK := by
  have hBridge1 : q11EdgeS002G010082F00LogArgument = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4739007240518586088362752788670648839 : Int) * 542869771195971424746360622406310858441 + (39812067587400904530145212646029344902 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082F00LogArgument.num = (542869771195971424746360622406310858441 : Int) ∧ q11EdgeS002G010082F00LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-4739007240518586088362752788670648839) (39812067587400904530145212646029344902) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 542869771195971424746360622406310858441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (542869771195971424746360622406310858441 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 542869771195971424746360622406310858441 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (542869771195971424746360622406310858441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082F00LogArgument / pow2z (3 : Int)) = N3.frac (542869771195971424746360622406310858441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (542869771195971424746360622406310858441 : Int) * 3 ≤ (4 : Int) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439237091592434870319686804333867424677 rfl
  have hBridge42 : (q11EdgeS002G010082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (516961601295087286139692167888200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516961601295087286139692167888199999999 rfl
  have hInt45 : (2 : Int) * 516961601295087286139692167888200000000 ≤ (542869771195971424746360622406310858441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594686110997739701959697531442532575323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 125 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G010082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 542869771195971424746360622406310858441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G010082F00LogDown_exact : rdn (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK) = q11EdgeS002G010082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogArgument = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516961601295087286139692167888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542869771195971424746360622406310858441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK) = N3.frac (542869771195971424746360622406310858441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (516961601295087286139692167888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154615012609 : Int) * 516961601295087286139692167888200000000 ≤ (542869771195971424746360622406310858441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371181900516592512258762117214019657216 rfl
  have hInt18 : (542869771195971424746360622406310858441 : Int) * 1099511627776 < ((1154615012609 : Int)+1) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145779700778494773880930050674180342783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK)) = N3.frac (1154615012609) 1099511627776 := root129_rdn_cert (1154615012609 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F00LogDown = N3.frac (1154615012609) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154615012609 : Int) * 1099511627776 = (1154615012609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK)) = q11EdgeS002G010082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F00LogUp_exact : rup (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK) = q11EdgeS002G010082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G010082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogArgument = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516961601295087286139692167888200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542869771195971424746360622406310858441 : Int) * 1 * (516961601295087286139692167888200000000 : Int) = (542869771195971424746360622406310858441 : Int) * 64620200161885910767461520986025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK) = N3.frac (542869771195971424746360622406310858441) (516961601295087286139692167888200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (516961601295087286139692167888200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154615012610 : Int)-1) * 516961601295087286139692167888200000000 < (542869771195971424746360622406310858441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371181900516592512258762117214019657215 rfl
  have hInt18 : (542869771195971424746360622406310858441 : Int) * 1099511627776 ≤ (1154615012610 : Int) * 516961601295087286139692167888200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145779700778494773880930050674180342784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK)) = N3.frac (1154615012610) 1099511627776 := root129_rup_cert (1154615012610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F00LogUp = N3.frac (577307506305) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154615012610 : Int) * 549755813888 = (577307506305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082F00LogArgument / pow2z q11EdgeS002G010082F00LogK)) = q11EdgeS002G010082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F00LogY_exact : logCoordinate q11EdgeS002G010082F00LogDown = q11EdgeS002G010082F00LogY := by
  have hBridge1 : q11EdgeS002G010082F00LogDown = N3.frac (1154615012609) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1154615012609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (55103384833 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082F00LogDown - (1 : Rat)) = N3.frac (55103384833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1154615012609 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2254126640385 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082F00LogDown + (1 : Rat)) = N3.frac (2254126640385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55103384833 : Int) * 1099511627776 * (2254126640385 : Int) = (55103384833 : Int) * 1099511627776 * (2254126640385 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082F00LogDown - (1 : Rat)) / (q11EdgeS002G010082F00LogDown + (1 : Rat))) = N3.frac (55103384833) (2254126640385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082F00LogDown = ((q11EdgeS002G010082F00LogDown - (1 : Rat)) / (q11EdgeS002G010082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082F00LogDown = N3.frac (55103384833) (2254126640385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt23 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55103384833 : Int) * 2254126640385 = (55103384833 : Int) * 2254126640385 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082F00LogDown = q11EdgeS002G010082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082F00LogH0 : Rat := ((12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908 : Rat) / 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625)
def q11EdgeS002G010082F00LogH1 : Rat := ((814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547 : Rat) / 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625)
def q11EdgeS002G010082F00LogH2 : Rat := ((96240245090381288824505136451793014572189467137858032026963916184076318048 : Rat) / 480995818516690540407681452924802260728776879996709654828309429619359265625)
def q11EdgeS002G010082F00LogH3 : Rat := ((94707982294401023527335441481190487121864419081149 : Rat) / 662647734365332099683004857663484962847589286699375)
def q11EdgeS002G010082F00LogH4 : Rat := ((2071084572852130425643388 : Rat) / 18630652006609012747476825)
def q11EdgeS002G010082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F00LogP1 : Rat := ((3036383020053694437889 : Rat) / 5081086910893367112948225)
def q11EdgeS002G010082F00LogP2 : Rat := ((9219621844470394158952091582220215678776321 : Rat) / 25817444196051899987649539908966946604451530650625)
def q11EdgeS002G010082F00LogP3 : Rat := ((27994303219866028129437295071005598262562358569953659143458426369 : Rat) / 131180677777279238293004032615855162016939149090011724044084389896188890625)
def q11EdgeS002G010082F00LogP4 : Rat := ((85001426955035672862550694066628290582096123193639213686288633515238559795323950295041 : Rat) / 666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625)
def q11EdgeS002G010082F00LogP5 : Rat := ((258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449 : Rat) / 3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625)
def q11EdgeS002G010082F00LogP6 : Rat := ((783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161 : Rat) / 17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625)
theorem q11EdgeS002G010082F00LogH6_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 6 0 = q11EdgeS002G010082F00LogH6 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082F00LogH5_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 5 1 = q11EdgeS002G010082F00LogH5 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5081086910893367112948225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH6)) = q11EdgeS002G010082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 5 0 q11EdgeS002G010082F00LogH6 q11EdgeS002G010082F00LogH5 q11EdgeS002G010082F00LogH6_exact hBridge32
theorem q11EdgeS002G010082F00LogH4_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 4 2 = q11EdgeS002G010082F00LogH4 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH4 = N3.frac (2071084572852130425643388) (18630652006609012747476825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55891956019827038242430475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (1 : Int) * (55891956019827038242430475 : Int) = (3036383020053694437889 : Int) * 5081086910893367112948225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH5) = N3.frac (3036383020053694437889) (55891956019827038242430475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55891956019827038242430475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18630652006609012747476825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55891956019827038242430475 + (3036383020053694437889 : Int) * 9) * (18630652006609012747476825 : Int) = (2071084572852130425643388 : Int) * 9 * 55891956019827038242430475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH5)) = N3.frac (2071084572852130425643388) (18630652006609012747476825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18630652006609012747476825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18630652006609012747476825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2071084572852130425643388 : Int) * 18630652006609012747476825 = (2071084572852130425643388 : Int) * 18630652006609012747476825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH5)) = q11EdgeS002G010082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 4 1 q11EdgeS002G010082F00LogH5 q11EdgeS002G010082F00LogH4 q11EdgeS002G010082F00LogH5_exact hBridge32
theorem q11EdgeS002G010082F00LogH3_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 3 3 = q11EdgeS002G010082F00LogH3 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH3 = N3.frac (94707982294401023527335441481190487121864419081149) (662647734365332099683004857663484962847589286699375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH4 = N3.frac (2071084572852130425643388) (18630652006609012747476825) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18630652006609012747476825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94663962052190299954714979666212137549655612385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (2071084572852130425643388 : Int) * (94663962052190299954714979666212137549655612385625 : Int) = (6288606030103367517208830711192796029829527932 : Int) * 5081086910893367112948225 * 18630652006609012747476825 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH4) = N3.frac (6288606030103367517208830711192796029829527932) (94663962052190299954714979666212137549655612385625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94663962052190299954714979666212137549655612385625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (662647734365332099683004857663484962847589286699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94663962052190299954714979666212137549655612385625 + (6288606030103367517208830711192796029829527932 : Int) * 7) * (662647734365332099683004857663484962847589286699375 : Int) = (94707982294401023527335441481190487121864419081149 : Int) * 7 * 94663962052190299954714979666212137549655612385625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH4)) = N3.frac (94707982294401023527335441481190487121864419081149) (662647734365332099683004857663484962847589286699375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (662647734365332099683004857663484962847589286699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (662647734365332099683004857663484962847589286699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94707982294401023527335441481190487121864419081149 : Int) * 662647734365332099683004857663484962847589286699375 = (94707982294401023527335441481190487121864419081149 : Int) * 662647734365332099683004857663484962847589286699375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH4)) = q11EdgeS002G010082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 3 2 q11EdgeS002G010082F00LogH4 q11EdgeS002G010082F00LogH3 q11EdgeS002G010082F00LogH4_exact hBridge32
theorem q11EdgeS002G010082F00LogH2_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 2 4 = q11EdgeS002G010082F00LogH2 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH2 = N3.frac (96240245090381288824505136451793014572189467137858032026963916184076318048) (480995818516690540407681452924802260728776879996709654828309429619359265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH3 = N3.frac (94707982294401023527335441481190487121864419081149) (662647734365332099683004857663484962847589286699375) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (662647734365332099683004857663484962847589286699375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (94707982294401023527335441481190487121864419081149 : Int) * (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) = (41081387043180742968845866832562426434091138516101061302030260204464923 : Int) * 5081086910893367112948225 * 662647734365332099683004857663484962847589286699375 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH3) = N3.frac (41081387043180742968845866832562426434091138516101061302030260204464923) (480995818516690540407681452924802260728776879996709654828309429619359265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 480995818516690540407681452924802260728776879996709654828309429619359265625 + (41081387043180742968845866832562426434091138516101061302030260204464923 : Int) * 5) * (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) = (96240245090381288824505136451793014572189467137858032026963916184076318048 : Int) * 5 * 480995818516690540407681452924802260728776879996709654828309429619359265625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH3)) = N3.frac (96240245090381288824505136451793014572189467137858032026963916184076318048) (480995818516690540407681452924802260728776879996709654828309429619359265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96240245090381288824505136451793014572189467137858032026963916184076318048 : Int) * 480995818516690540407681452924802260728776879996709654828309429619359265625 = (96240245090381288824505136451793014572189467137858032026963916184076318048 : Int) * 480995818516690540407681452924802260728776879996709654828309429619359265625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH3)) = q11EdgeS002G010082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 2 3 q11EdgeS002G010082F00LogH3 q11EdgeS002G010082F00LogH2 q11EdgeS002G010082F00LogH3_exact hBridge32
theorem q11EdgeS002G010082F00LogH1_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 1 5 = q11EdgeS002G010082F00LogH1 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH1 = N3.frac (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547) (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH2 = N3.frac (96240245090381288824505136451793014572189467137858032026963916184076318048) (480995818516690540407681452924802260728776879996709654828309429619359265625) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480995818516690540407681452924802260728776879996709654828309429619359265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (96240245090381288824505136451793014572189467137858032026963916184076318048 : Int) * (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) = (292222246038239676574870771529122518871980932103870626867263141955204113275856832710264145720672 : Int) * 5081086910893367112948225 * 480995818516690540407681452924802260728776879996709654828309429619359265625 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH2) = N3.frac (292222246038239676574870771529122518871980932103870626867263141955204113275856832710264145720672) (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 + (292222246038239676574870771529122518871980932103870626867263141955204113275856832710264145720672 : Int) * 3) * (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) = (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547 : Int) * 3 * 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH2)) = N3.frac (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547) (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547 : Int) * 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 = (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547 : Int) * 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH2)) = q11EdgeS002G010082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 1 4 q11EdgeS002G010082F00LogH2 q11EdgeS002G010082F00LogH1 q11EdgeS002G010082F00LogH2_exact hBridge32
theorem q11EdgeS002G010082F00LogH0_exact : hsum (q11EdgeS002G010082F00LogY ^ 2) 0 6 = q11EdgeS002G010082F00LogH0 := by
  have hBridge1 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt2 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge6 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge8 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F00LogH0 = N3.frac (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908) (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F00LogH1 = N3.frac (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547) (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625) := rfl
  have hInt19 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3036383020053694437889 : Int) * (814952741465904162048148372705099972925826500865397640784639553521907307641738664856931619028142547 : Int) * (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) = (2474508666333279735949437407162717919020109720103510074681246315506698508669126268380042449122291233739378750532929763283 : Int) * 5081086910893367112948225 * 2443981557659597767114720505800712551220863559799881310473316871139856310585388424072664064647265625 := rfl
  have hBridge23 : ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH1) = N3.frac (2474508666333279735949437407162717919020109720103510074681246315506698508669126268380042449122291233739378750532929763283) (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 + (2474508666333279735949437407162717919020109720103510074681246315506698508669126268380042449122291233739378750532929763283 : Int) * 1) * (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) = (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908 : Int) * 1 * 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH1)) = N3.frac (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908) (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908 : Int) * 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 = (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908 : Int) * 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F00LogY ^ 2) * q11EdgeS002G010082F00LogH1)) = q11EdgeS002G010082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 0 5 q11EdgeS002G010082F00LogH1 q11EdgeS002G010082F00LogH0 q11EdgeS002G010082F00LogH1_exact hBridge32
theorem q11EdgeS002G010082F00LogP0_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F00LogP0 := by
  have hBridge1 : q11EdgeS002G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082F00LogP1_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F00LogP1 := by
  have hBridge1 : q11EdgeS002G010082F00LogP1 = N3.frac (3036383020053694437889) (5081086910893367112948225) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3036383020053694437889 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 1 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP0 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3036383020053694437889 : Int) * 5081086910893367112948225 = (3036383020053694437889 : Int) * 5081086910893367112948225 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP0 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 0 q11EdgeS002G010082F00LogP0 q11EdgeS002G010082F00LogP1 q11EdgeS002G010082F00LogP0_exact hBridge19
theorem q11EdgeS002G010082F00LogP2_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F00LogP2 := by
  have hBridge1 : q11EdgeS002G010082F00LogP2 = N3.frac (9219621844470394158952091582220215678776321) (25817444196051899987649539908966946604451530650625) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP1 = N3.frac (3036383020053694437889) (5081086910893367112948225) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25817444196051899987649539908966946604451530650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3036383020053694437889 : Int) * (3036383020053694437889 : Int) * (25817444196051899987649539908966946604451530650625 : Int) = (9219621844470394158952091582220215678776321 : Int) * 5081086910893367112948225 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP1 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (9219621844470394158952091582220215678776321) (25817444196051899987649539908966946604451530650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25817444196051899987649539908966946604451530650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25817444196051899987649539908966946604451530650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9219621844470394158952091582220215678776321 : Int) * 25817444196051899987649539908966946604451530650625 = (9219621844470394158952091582220215678776321 : Int) * 25817444196051899987649539908966946604451530650625 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP1 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 1 q11EdgeS002G010082F00LogP1 q11EdgeS002G010082F00LogP2 q11EdgeS002G010082F00LogP1_exact hBridge19
theorem q11EdgeS002G010082F00LogP3_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F00LogP3 := by
  have hBridge1 : q11EdgeS002G010082F00LogP3 = N3.frac (27994303219866028129437295071005598262562358569953659143458426369) (131180677777279238293004032615855162016939149090011724044084389896188890625) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP2 = N3.frac (9219621844470394158952091582220215678776321) (25817444196051899987649539908966946604451530650625) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (25817444196051899987649539908966946604451530650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131180677777279238293004032615855162016939149090011724044084389896188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9219621844470394158952091582220215678776321 : Int) * (3036383020053694437889 : Int) * (131180677777279238293004032615855162016939149090011724044084389896188890625 : Int) = (27994303219866028129437295071005598262562358569953659143458426369 : Int) * 25817444196051899987649539908966946604451530650625 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP2 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (27994303219866028129437295071005598262562358569953659143458426369) (131180677777279238293004032615855162016939149090011724044084389896188890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131180677777279238293004032615855162016939149090011724044084389896188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131180677777279238293004032615855162016939149090011724044084389896188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27994303219866028129437295071005598262562358569953659143458426369 : Int) * 131180677777279238293004032615855162016939149090011724044084389896188890625 = (27994303219866028129437295071005598262562358569953659143458426369 : Int) * 131180677777279238293004032615855162016939149090011724044084389896188890625 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP2 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 2 q11EdgeS002G010082F00LogP2 q11EdgeS002G010082F00LogP3 q11EdgeS002G010082F00LogP2_exact hBridge19
theorem q11EdgeS002G010082F00LogP4_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F00LogP4 := by
  have hBridge1 : q11EdgeS002G010082F00LogP4 = N3.frac (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041) (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP3 = N3.frac (27994303219866028129437295071005598262562358569953659143458426369) (131180677777279238293004032615855162016939149090011724044084389896188890625) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (131180677777279238293004032615855162016939149090011724044084389896188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27994303219866028129437295071005598262562358569953659143458426369 : Int) * (3036383020053694437889 : Int) * (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 : Int) = (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041 : Int) * 131180677777279238293004032615855162016939149090011724044084389896188890625 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP3 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041) (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041 : Int) * 666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 = (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041 : Int) * 666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP3 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 3 q11EdgeS002G010082F00LogP3 q11EdgeS002G010082F00LogP4 q11EdgeS002G010082F00LogP3_exact hBridge19
theorem q11EdgeS002G010082F00LogP5_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F00LogP5 := by
  have hBridge1 : q11EdgeS002G010082F00LogP5 = N3.frac (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449) (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP4 = N3.frac (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041) (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85001426955035672862550694066628290582096123193639213686288633515238559795323950295041 : Int) * (3036383020053694437889 : Int) * (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 : Int) = (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449 : Int) * 666540424816253936485832865218376150332962789036331266492722783038142630159651388383453835812890625 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP4 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449) (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449 : Int) * 3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 = (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449 : Int) * 3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP4 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 4 q11EdgeS002G010082F00LogP4 q11EdgeS002G010082F00LogP5 q11EdgeS002G010082F00LogP4_exact hBridge19
theorem q11EdgeS002G010082F00LogP6_exact : (q11EdgeS002G010082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F00LogP6 := by
  have hBridge1 : q11EdgeS002G010082F00LogP6 = N3.frac (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161) (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625) := rfl
  have hBridge2 : q11EdgeS002G010082F00LogP5 = N3.frac (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449) (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625) := rfl
  have hBridge3 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hInt4 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge8 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge10 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge9.trans hBridge8
  have hInt11 : (3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258096889486604724414237254685422441251776998049304884385446966703826497974986978659134317005571202199208449 : Int) * (3036383020053694437889 : Int) * (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 : Int) = (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161 : Int) * 3386749828115172326895516976127257673552114188263925842994221510409757885686626007974648000988219703584603533491803212890625 * 5081086910893367112948225 := rfl
  have hBridge15 : (q11EdgeS002G010082F00LogP5 * (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161) (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161 : Int) * 17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 = (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161 : Int) * 17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 := rfl
  have hBridge19 : (q11EdgeS002G010082F00LogP5 * (q11EdgeS002G010082F00LogY ^ 2)) = q11EdgeS002G010082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00LogY ^ 2) 5 q11EdgeS002G010082F00LogP5 q11EdgeS002G010082F00LogP6 q11EdgeS002G010082F00LogP5_exact hBridge19
def q11EdgeS002G010082F00LogPositive : QI := ⟨((585034304503 : Rat) / 274877906944), ((1170068609007 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082F00LogPositive_exact : logPos q11EdgeS002G010082F00LogArgument q11EdgeS002G010082F00LogK = q11EdgeS002G010082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082F00LogArgument q11EdgeS002G010082F00LogK q11EdgeS002G010082F00LogDown q11EdgeS002G010082F00LogUp q11EdgeS002G010082F00LogY q11EdgeS002G010082F00LogH0 q11EdgeS002G010082F00LogP6 q11EdgeS002G010082F00LogPositive
    q11EdgeS002G010082F00LogDown_exact q11EdgeS002G010082F00LogUp_exact q11EdgeS002G010082F00LogY_exact q11EdgeS002G010082F00LogH0_exact q11EdgeS002G010082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00LogDown = N3.frac (1154615012609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082F00LogUp = N3.frac (577307506305) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082F00LogY = N3.frac (55103384833) (2254126640385) := rfl
  have hBridge7 : q11EdgeS002G010082F00LogH0 = N3.frac (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908) (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625) := rfl
  have hBridge8 : q11EdgeS002G010082F00LogP6 = N3.frac (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161) (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1154615012609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154615012608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2254126640385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2254126640384 rfl
  have hInt15 : (0 : Int) * 2254126640385 ≤ (55103384833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55103384833 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G010082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55103384833 : Int) * (12420557211755298478352845016540440854276772133354498267720160117817952279359631155508756046072594537710619001553811377028908 : Int) * (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) = (684414743879645683479456138906834162700688248757283313257815844524501244685583278366935452307853655066241969633261893266317573689752364 : Int) * 2254126640385 * 12418082703088965198616895579133278136357752023634394757645478871502445580850962029240376003623472246476879622803278447265625 := rfl
  have hBridge21 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0) = N3.frac (684414743879645683479456138906834162700688248757283313257815844524501244685583278366935452307853655066241969633261893266317573689752364) (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (684414743879645683479456138906834162700688248757283313257815844524501244685583278366935452307853655066241969633261893266317573689752364 : Int) * (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) = (1368829487759291366958912277813668325401376497514566626515631689049002489371166556733870904615707310132483939266523786532635147379504728 : Int) * 1 * 27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) = N3.frac (1368829487759291366958912277813668325401376497514566626515631689049002489371166556733870904615707310132483939266523786532635147379504728) (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38789845755257892284625787385872694008150944403830887146945371390785847423760347578992125456545625548474868824722131985330910339715876595958532100871480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55103384833 : Int) * (783681012765801470065052040850786366322859511209002765183671580084262855566496909675848130656210299845627271367588438269794524161 : Int) * (38789845755257892284625787385872694008150944403830887146945371390785847423760347578992125456545625548474868824722131985330910339715876595958532100871480712890625 : Int) = (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 2254126640385 * 17208370222106362998804201005908468665662983321802469167416175322487923715147830801848919454602511400358988674914875832126576146736433929668212890625 := rfl
  have hBridge31 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) = N3.frac (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113) (38789845755257892284625787385872694008150944403830887146945371390785847423760347578992125456545625548474868824722131985330910339715876595958532100871480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2254126640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55103384833 : Int) * (55103384833 : Int) * (5081086910893367112948225 : Int) = (3036383020053694437889 : Int) * 2254126640385 * 2254126640385 := rfl
  have hBridge36 : (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) = N3.frac (3036383020053694437889) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G010082F00LogY ^ 2) = (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogY) := pow_two q11EdgeS002G010082F00LogY
  have hBridge38 : (q11EdgeS002G010082F00LogY ^ 2) = N3.frac (3036383020053694437889) (5081086910893367112948225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5081086910893367112948225 - (3036383020053694437889 : Int) * 1) * (5081086910893367112948225 : Int) = (5078050527873313418510336 : Int) * 1 * 5081086910893367112948225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2)) = N3.frac (5078050527873313418510336) (5081086910893367112948225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38789845755257892284625787385872694008150944403830887146945371390785847423760347578992125456545625548474868824722131985330910339715876595958532100871480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5081086910893367112948225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38766665512316316921549877574213854336039996862112052328783937669115875040021846495990808502139178066495355423088965022083886961887684208520513296793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5078050527873313418510336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 5081086910893367112948225 * (38766665512316316921549877574213854336039996862112052328783937669115875040021846495990808502139178066495355423088965022083886961887684208520513296793600000000000 : Int) = (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 38789845755257892284625787385872694008150944403830887146945371390785847423760347578992125456545625548474868824722131985330910339715876595958532100871480712890625 * (5078050527873313418510336 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))) = N3.frac (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113) (38766665512316316921549877574213854336039996862112052328783937669115875040021846495990808502139178066495355423088965022083886961887684208520513296793600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38766665512316316921549877574213854336039996862112052328783937669115875040021846495990808502139178066495355423088965022083886961887684208520513296793600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * (19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 : Int) = (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 1 * 38766665512316316921549877574213854336039996862112052328783937669115875040021846495990808502139178066495355423088965022083886961887684208520513296793600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2)))) = N3.frac (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113) (19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G010082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G010082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G010082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G010082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((577307506305 : Int) * 1099511627776 - (1154615012609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154615012609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1154615012609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1154615012609 : Int) = (1 : Int) * 1099511627776 * (1154615012609 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) / q11EdgeS002G010082F00LogDown) = N3.frac (1) (1154615012609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1368829487759291366958912277813668325401376497514566626515631689049002489371166556733870904615707310132483939266523786532635147379504728 : Int) * 19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 - (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625) * (213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000 : Int) = (10426477954326940101192592384390321185160058063808379629507760224427231730911467889701492163315555986219758356511790412260719435919855530783797869803384149351669 : Int) * 27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 * 19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) = N3.frac (10426477954326940101192592384390321185160058063808379629507760224427231730911467889701492163315555986219758356511790412260719435919855530783797869803384149351669) (213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G010082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10426477954326940101192592384390321185160058063808379629507760224427231730911467889701492163315555986219758356511790412260719435919855530783797869803384149351669 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000) * (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Int) = (4431621667942124680178101969117969678535752002009011201235515372554492282201169583344845921301404404718479121127896446323755919282658977804215052850118423225216096179277 : Int) * 213216660317739743068524326658176198848219982741616287808311657180137312720120155727949446761765479365724454826989307621461378290382263146862823132364800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogK : Rat) * L2.lo)) = N3.frac (4431621667942124680178101969117969678535752002009011201235515372554492282201169583344845921301404404718479121127896446323755919282658977804215052850118423225216096179277) (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1368829487759291366958912277813668325401376497514566626515631689049002489371166556733870904615707310132483939266523786532635147379504728 : Int) * 19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 + (43183476432749144106671692151172917874158238771143956464076989005268314697408175435573500829212820973771920026447947917141952344679699450113 : Int) * 27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625) * (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) = (2085295590865388020428525773182160471101367058226836764547848295478479754624232329563479017331707169160475074950894494736740335300342076992184164277267507450831 : Int) * 27991931043537008584924487080490055155659873489485933372584259581504308774474868928366810894641950081479217316727620082098542670947265625 * 19383332756158158460774938787106927168019998431056026164391968834557937520010923247995404251069589033247677711544482511041943480943842104260256648396800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) = N3.frac (2085295590865388020428525773182160471101367058226836764547848295478479754624232329563479017331707169160475074950894494736740335300342076992184164277267507450831) (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154615012609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2085295590865388020428525773182160471101367058226836764547848295478479754624232329563479017331707169160475074950894494736740335300342076992184164277267507450831 : Int) * 1154615012609 + (1 : Int) * 42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000) * (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) = (2085295590902320964828053280342610082050060861198012294819645384867213515517242962063535716709746573546053164595833074810935894312446087484388911602707507450831 : Int) * 42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 * 1154615012609 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) / q11EdgeS002G010082F00LogDown)) = N3.frac (2085295590902320964828053280342610082050060861198012294819645384867213515517242962063535716709746573546053164595833074810935894312446087484388911602707507450831) (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G010082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2085295590902320964828053280342610082050060861198012294819645384867213515517242962063535716709746573546053164595833074810935894312446087484388911602707507450831 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000) * (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Int) = (4431621667943928046619384430038633237659734611600380443824725593727672796948236789322937702145091292889322439553215502963317768893238497623575705419271745269582057794483 : Int) * 42643332063547948613704865331635239769643996548323257561662331436027462544024031145589889352353095873144890965397861524292275658076452629372564626472960000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) / q11EdgeS002G010082F00LogDown)) + ((q11EdgeS002G010082F00LogK : Rat) * L2.hi)) = N3.frac (4431621667943928046619384430038633237659734611600380443824725593727672796948236789322937702145091292889322439553215502963317768893238497623575705419271745269582057794483) (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340137218012 : Int) * 2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 ≤ (4431621667942124680178101969117969678535752002009011201235515372554492282201169583344845921301404404718479121127896446323755919282658977804215052850118423225216096179277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138070330691558709599774547313660738516693245667338484934363633967183339630133583572613678082054496585686274762172354311541507980720524830705452899833759433028588797952 rfl
  have hInt114 : (4431621667942124680178101969117969678535752002009011201235515372554492282201169583344845921301404404718479121127896446323755919282658977804215052850118423225216096179277 : Int) * 1099511627776 < ((2340137218012 : Int)+1) * 2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944123617723868468803783330207591203360455023293758075693679893182595104902289812208142637950811512845216604407645102929292264386293763712876804252166240566971411202047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogK : Rat) * L2.lo))) = N3.frac (2340137218012) 1099511627776 := root129_rdn_cert (2340137218012 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340137218014 : Int)-1) * 2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 < (4431621667943928046619384430038633237659734611600380443824725593727672796948236789322937702145091292889322439553215502963317768893238497623575705419271745269582057794483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38698753607222463074114156248144468362251096628997100687008271450841462137682337560682388041204711630832453509744681828307282887390822202488722866596304815711802359807 rfl
  have hInt118 : (4431621667943928046619384430038633237659734611600380443824725593727672796948236789322937702145091292889322439553215502963317768893238497623575705419271745269582057794483 : Int) * 1099511627776 ≤ (2340137218014 : Int) * 2082193948415427178403557877521251941877148268961096560628043527149778444532423395780756316032866009430902879169817457240833772367014288543582257152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043495194808204715329443721273107473514897172332099459941035255698936982394741058220073927991661297800070425660072775412526489479623466341093534285403695184288197640192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) / q11EdgeS002G010082F00LogDown)) + ((q11EdgeS002G010082F00LogK : Rat) * L2.hi))) = N3.frac (2340137218014) 1099511627776 := root129_rup_cert (2340137218014 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G010082F00LogPositive.lo = N3.frac (585034304503) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G010082F00LogPositive.hi = N3.frac (1170068609007) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340137218012 : Int) * 274877906944 = (585034304503 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogK : Rat) * L2.lo))) = q11EdgeS002G010082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340137218014 : Int) * 549755813888 = (1170068609007 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F00LogY * q11EdgeS002G010082F00LogP6) / ((1 : Rat) - (q11EdgeS002G010082F00LogY ^ 2))))) + ((q11EdgeS002G010082F00LogUp - q11EdgeS002G010082F00LogDown) / q11EdgeS002G010082F00LogDown)) + ((q11EdgeS002G010082F00LogK : Rat) * L2.hi))) = q11EdgeS002G010082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G010082F00LogValue : QI := ⟨((585034304503 : Rat) / 274877906944), ((1170068609007 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082F00LogValue_exact : logI q11EdgeS002G010082F00LogArgument = q11EdgeS002G010082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082F00LogArgument q11EdgeS002G010082F00LogK q11EdgeS002G010082F00LogPositive q11EdgeS002G010082F00LogValue q11EdgeS002G010082F00LogK_exact q11EdgeS002G010082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00LogArgument = N3.frac (542869771195971424746360622406310858441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (542869771195971424746360622406310858441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542869771195971424746360622406310858440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F00LogPositive.lo = N3.frac (585034304503) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G010082F00LogPositive.hi = N3.frac (1170068609007) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082F00LogValue.lo = N3.frac (585034304503) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G010082F00LogValue.hi = N3.frac (1170068609007) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585034304503 : Int) * 274877906944 = (585034304503 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G010082F00LogPositive.lo = q11EdgeS002G010082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170068609007 : Int) * 549755813888 = (1170068609007 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082F00LogPositive.hi = q11EdgeS002G010082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082F00AtanMagnitude : Rat := ((7754908811711983007 : Rat) / 424561878000000000)
def q11EdgeS002G010082F00AtanReduced : Rat := ((424561878000000000 : Rat) / 7754908811711983007)
def q11EdgeS002G010082F00AtanRatio : Rat := ((424561878000000000 : Rat) / 7754908811711983007)
def q11EdgeS002G010082F00AtanDown : Rat := ((60195513951 : Rat) / 1099511627776)
def q11EdgeS002G010082F00AtanUp : Rat := ((1881109811 : Rat) / 34359738368)
def q11EdgeS002G010082F00AtanIndex : Nat := 0
theorem q11EdgeS002G010082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082F00AtanArgument = q11EdgeS002G010082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082F00AtanArgument = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (0 : Int) * 424561878000000000 ≤ (7754908811711983007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7754908811711983007 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082F00AtanMagnitude = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7754908811711983007 : Int) * 424561878000000000 = (7754908811711983007 : Int) * 424561878000000000 := rfl
  have hBridge11 : q11EdgeS002G010082F00AtanArgument = q11EdgeS002G010082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082F00AtanMagnitude = q11EdgeS002G010082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G010082F00AtanMagnitude = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (1 : Int) * 424561878000000000 < (7754908811711983007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7330346933711983006 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 424561878000000000 * (7754908811711983007 : Int) = (424561878000000000 : Int) * 1 * (7754908811711983007 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082F00AtanMagnitude) = N3.frac (424561878000000000) (7754908811711983007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082F00AtanReduced = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hInt14 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (424561878000000000 : Int) * 7754908811711983007 = (424561878000000000 : Int) * 7754908811711983007 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082F00AtanMagnitude) = q11EdgeS002G010082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082F00AtanIndex_exact : atIdx q11EdgeS002G010082F00AtanReduced = q11EdgeS002G010082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G010082F00AtanReduced = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7754908811711983007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7754908811711983006 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (424561878000000000 : Int) * 8 < (1 : Int) * 7754908811711983007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4358413787711983006 rfl
  have hBridge13 : q11EdgeS002G010082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082F00AtanIndex]
theorem q11EdgeS002G010082F00AtanRatio_exact : (q11EdgeS002G010082F00AtanReduced - (q11EdgeS002G010082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082F00AtanReduced * ((q11EdgeS002G010082F00AtanIndex : Rat) / 4)) = q11EdgeS002G010082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G010082F00AtanReduced = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((424561878000000000 : Int) * 1 - (0 : Int) * 7754908811711983007) * (7754908811711983007 : Int) = (424561878000000000 : Int) * 7754908811711983007 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082F00AtanReduced - ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (424561878000000000) (7754908811711983007) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424561878000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7754908811711983007 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082F00AtanReduced * ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082F00AtanReduced * ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (424561878000000000 : Int) * 1 * (7754908811711983007 : Int) = (424561878000000000 : Int) * 7754908811711983007 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F00AtanReduced - ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F00AtanReduced * ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (424561878000000000) (7754908811711983007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082F00AtanRatio = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hInt35 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7754908811711983007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (424561878000000000 : Int) * 7754908811711983007 = (424561878000000000 : Int) * 7754908811711983007 := rfl
  have hBridge38 : ((q11EdgeS002G010082F00AtanReduced - ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F00AtanReduced * ((q11EdgeS002G010082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082F00AtanDown_exact : rdn q11EdgeS002G010082F00AtanRatio = q11EdgeS002G010082F00AtanDown := by
  have hBridge1 : q11EdgeS002G010082F00AtanRatio = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hInt2 : 0 < (7754908811711983007 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60195513951 : Int) * 7754908811711983007 ≤ (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7274018036256569343 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 < ((60195513951 : Int)+1) * 7754908811711983007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480890775455413663 rfl
  have hBridge5 : (rdn q11EdgeS002G010082F00AtanRatio) = N3.frac (60195513951) 1099511627776 := root129_rdn_cert (60195513951 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60195513951 : Int) * 1099511627776 = (60195513951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082F00AtanRatio) = q11EdgeS002G010082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082F00AtanUp_exact : rup q11EdgeS002G010082F00AtanRatio = q11EdgeS002G010082F00AtanUp := by
  have hBridge1 : q11EdgeS002G010082F00AtanRatio = N3.frac (424561878000000000) (7754908811711983007) := rfl
  have hInt2 : 0 < (7754908811711983007 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60195513952 : Int)-1) * 7754908811711983007 < (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7274018036256569342 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 ≤ (60195513952 : Int) * 7754908811711983007 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480890775455413664 rfl
  have hBridge5 : (rup q11EdgeS002G010082F00AtanRatio) = N3.frac (60195513952) 1099511627776 := root129_rup_cert (60195513952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F00AtanUp = N3.frac (1881109811) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60195513952 : Int) * 34359738368 = (1881109811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082F00AtanRatio) = q11EdgeS002G010082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082F00AtanH0 : Rat := ((993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G010082F00AtanH1 : Rat := ((820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G010082F00AtanH2 : Rat := ((135756635022983911196449461438215637752740656270802281236817685544895915677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G010082F00AtanH3 : Rat := ((16039131943440294534653758001861176544713772545415 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G010082F00AtanH4 : Rat := ((13265572516662495601094327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G010082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F00AtanP1 : Rat := ((3623499899825035630401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G010082F00AtanP2 : Rat := ((13129751524032043248539533450429175475420801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G010082F00AtanP3 : Rat := ((47575653332057717609484898658020148744685810878365548433783371201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G010082F00AtanP4 : Rat := ((172390375082821762358692726959819856617543264838622312811605837519289570563288023481601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G010082F00AtanP5 : Rat := ((624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G010082F00AtanP6 : Rat := ((2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G010082F00AtanH6_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 6 0 = q11EdgeS002G010082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082F00AtanH5_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 5 1 = q11EdgeS002G010082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3623499899825035630401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH6)) = q11EdgeS002G010082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 5 0 q11EdgeS002G010082F00AtanH6 q11EdgeS002G010082F00AtanH5 q11EdgeS002G010082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_634023bf0852dd58 : q11EdgeS002G010082F00AtanH4 = N3.frac (13265572516662495601094327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanH4_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 4 2 = q11EdgeS002G010082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH4 = N3.frac (13265572516662495601094327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_634023bf0852dd58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3623499899825035630401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3623499899825035630401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH5) = N3.frac (-3623499899825035630401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3623499899825035630401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265572516662495601094327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH5)) = N3.frac (13265572516662495601094327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265572516662495601094327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265572516662495601094327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH5)) = q11EdgeS002G010082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 4 1 q11EdgeS002G010082F00AtanH5 q11EdgeS002G010082F00AtanH4 q11EdgeS002G010082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8994435889b5c499 : q11EdgeS002G010082F00AtanH3 = N3.frac (16039131943440294534653758001861176544713772545415) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanH3_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 3 3 = q11EdgeS002G010082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH3 = N3.frac (16039131943440294534653758001861176544713772545415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8994435889b5c499
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH4 = N3.frac (13265572516662495601094327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_634023bf0852dd58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3623499899825035630401 : Int) * (13265572516662495601094327 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5340866742805366512396451145419524500212203903 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH4) = N3.frac (-5340866742805366512396451145419524500212203903) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5340866742805366512396451145419524500212203903 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039131943440294534653758001861176544713772545415 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH4)) = N3.frac (16039131943440294534653758001861176544713772545415) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039131943440294534653758001861176544713772545415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039131943440294534653758001861176544713772545415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH4)) = q11EdgeS002G010082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 3 2 q11EdgeS002G010082F00AtanH4 q11EdgeS002G010082F00AtanH3 q11EdgeS002G010082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bead5361db729008 : q11EdgeS002G010082F00AtanH2 = N3.frac (135756635022983911196449461438215637752740656270802281236817685544895915677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanH2_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 2 4 = q11EdgeS002G010082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH2 = N3.frac (135756635022983911196449461438215637752740656270802281236817685544895915677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bead5361db729008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH3 = N3.frac (16039131943440294534653758001861176544713772545415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8994435889b5c499
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3623499899825035630401 : Int) * (16039131943440294534653758001861176544713772545415 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58117792990336436292889223797817593195120757724075707709198390927161415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH3) = N3.frac (-58117792990336436292889223797817593195120757724075707709198390927161415) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58117792990336436292889223797817593195120757724075707709198390927161415 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135756635022983911196449461438215637752740656270802281236817685544895915677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH3)) = N3.frac (135756635022983911196449461438215637752740656270802281236817685544895915677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135756635022983911196449461438215637752740656270802281236817685544895915677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135756635022983911196449461438215637752740656270802281236817685544895915677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH3)) = q11EdgeS002G010082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 2 3 q11EdgeS002G010082F00AtanH3 q11EdgeS002G010082F00AtanH2 q11EdgeS002G010082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a813f7e3d344e40 : q11EdgeS002G010082F00AtanH1 = N3.frac (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanH1_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 1 5 = q11EdgeS002G010082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH1 = N3.frac (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a813f7e3d344e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH2 = N3.frac (135756635022983911196449461438215637752740656270802281236817685544895915677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bead5361db729008
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3623499899825035630401 : Int) * (135756635022983911196449461438215637752740656270802281236817685544895915677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-491914153406366125856265598978022041707891533776354425022422292523590883585761003601503833696477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH2) = N3.frac (-491914153406366125856265598978022041707891533776354425022422292523590883585761003601503833696477) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-491914153406366125856265598978022041707891533776354425022422292523590883585761003601503833696477 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH2)) = N3.frac (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH2)) = q11EdgeS002G010082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 1 4 q11EdgeS002G010082F00AtanH2 q11EdgeS002G010082F00AtanH1 q11EdgeS002G010082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75b76d8ff1a848a9 : q11EdgeS002G010082F00AtanH0 = N3.frac (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanH0_exact : hsum (-q11EdgeS002G010082F00AtanDown ^ 2) 0 6 = q11EdgeS002G010082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge8 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (-3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F00AtanH0 = N3.frac (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b76d8ff1a848a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F00AtanH1 = N3.frac (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a813f7e3d344e40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3623499899825035630401 : Int) * (820879266369331283344514560078343497996917566505982253154543752133983821774789328748035891969492329 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-991485313152573548302840174831619672939565606787819614146125209472549596029326788292761465164144596478133069372149564643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH1) = N3.frac (-991485313152573548302840174831619672939565606787819614146125209472549596029326788292761465164144596478133069372149564643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-991485313152573548302840174831619672939565606787819614146125209472549596029326788292761465164144596478133069372149564643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH1)) = N3.frac (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F00AtanDown ^ 2)) * q11EdgeS002G010082F00AtanH1)) = q11EdgeS002G010082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F00AtanDown ^ 2) 0 5 q11EdgeS002G010082F00AtanH1 q11EdgeS002G010082F00AtanH0 q11EdgeS002G010082F00AtanH1_exact hBridge33
theorem q11EdgeS002G010082F00AtanP0_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64203411dcf0722a : q11EdgeS002G010082F00AtanP1 = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP1_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP1 = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64203411dcf0722a
  have hBridge2 : q11EdgeS002G010082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP0 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3623499899825035630401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3623499899825035630401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP0 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 0 q11EdgeS002G010082F00AtanP0 q11EdgeS002G010082F00AtanP1 q11EdgeS002G010082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e17f717e01e01497 : q11EdgeS002G010082F00AtanP2 = N3.frac (13129751524032043248539533450429175475420801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP2_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP2 = N3.frac (13129751524032043248539533450429175475420801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e17f717e01e01497
  have hBridge2 : q11EdgeS002G010082F00AtanP1 = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64203411dcf0722a
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3623499899825035630401 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13129751524032043248539533450429175475420801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP1 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (13129751524032043248539533450429175475420801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13129751524032043248539533450429175475420801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13129751524032043248539533450429175475420801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP1 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 1 q11EdgeS002G010082F00AtanP1 q11EdgeS002G010082F00AtanP2 q11EdgeS002G010082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6cf23f62a3364671 : q11EdgeS002G010082F00AtanP3 = N3.frac (47575653332057717609484898658020148744685810878365548433783371201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP3_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP3 = N3.frac (47575653332057717609484898658020148744685810878365548433783371201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cf23f62a3364671
  have hBridge2 : q11EdgeS002G010082F00AtanP2 = N3.frac (13129751524032043248539533450429175475420801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e17f717e01e01497
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13129751524032043248539533450429175475420801 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (47575653332057717609484898658020148744685810878365548433783371201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP2 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (47575653332057717609484898658020148744685810878365548433783371201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47575653332057717609484898658020148744685810878365548433783371201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (47575653332057717609484898658020148744685810878365548433783371201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP2 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 2 q11EdgeS002G010082F00AtanP2 q11EdgeS002G010082F00AtanP3 q11EdgeS002G010082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa1a060e3437e016 : q11EdgeS002G010082F00AtanP4 = N3.frac (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP4_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP4 = N3.frac (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa1a060e3437e016
  have hBridge2 : q11EdgeS002G010082F00AtanP3 = N3.frac (47575653332057717609484898658020148744685810878365548433783371201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cf23f62a3364671
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47575653332057717609484898658020148744685810878365548433783371201 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP3 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP3 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 3 q11EdgeS002G010082F00AtanP3 q11EdgeS002G010082F00AtanP4 q11EdgeS002G010082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_968bf680af375b65 : q11EdgeS002G010082F00AtanP5 = N3.frac (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP5_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP5 = N3.frac (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_968bf680af375b65
  have hBridge2 : q11EdgeS002G010082F00AtanP4 = N3.frac (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa1a060e3437e016
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172390375082821762358692726959819856617543264838622312811605837519289570563288023481601 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP4 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP4 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 4 q11EdgeS002G010082F00AtanP4 q11EdgeS002G010082F00AtanP5 q11EdgeS002G010082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee95009239007710 : q11EdgeS002G010082F00AtanP6 = N3.frac (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanP6_exact : (q11EdgeS002G010082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G010082F00AtanP6 = N3.frac (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee95009239007710
  have hBridge2 : q11EdgeS002G010082F00AtanP5 = N3.frac (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_968bf680af375b65
  have hBridge3 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60195513951 : Int) * (60195513951 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3623499899825035630401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F00AtanDown ^ 2) = (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanDown) := pow_two q11EdgeS002G010082F00AtanDown
  have hBridge10 : (q11EdgeS002G010082F00AtanDown ^ 2) = N3.frac (3623499899825035630401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624656506843404974323245793204467694181411245372730440834024615661824010394686175040837758978774971859752001 : Int) * (3623499899825035630401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F00AtanP5 * (q11EdgeS002G010082F00AtanDown ^ 2)) = N3.frac (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F00AtanP5 * (q11EdgeS002G010082F00AtanDown ^ 2)) = q11EdgeS002G010082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F00AtanDown ^ 2) 5 q11EdgeS002G010082F00AtanP5 q11EdgeS002G010082F00AtanP6 q11EdgeS002G010082F00AtanP5_exact hBridge19
def q11EdgeS002G010082F00AtanSeries : QI := ⟨((939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Rat) / (5005 * 2 ^ 520)), ((939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G010082F00AtanShifted : QI := ⟨((939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Rat) / (5005 * 2 ^ 520)), ((939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G010082F00AtanPositive : QI := ⟨((496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G010082F00AtanValue : QI := ⟨((208371668177 : Rat) / 137438953472), ((833486672709 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_552671789634d790 : q11EdgeS002G010082F00AtanSeries.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e6f4c074032da03 : q11EdgeS002G010082F00AtanSeries.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanSeries_exact : atser q11EdgeS002G010082F00AtanRatio = q11EdgeS002G010082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082F00AtanRatio q11EdgeS002G010082F00AtanDown q11EdgeS002G010082F00AtanUp q11EdgeS002G010082F00AtanH0 q11EdgeS002G010082F00AtanP6 q11EdgeS002G010082F00AtanSeries
    q11EdgeS002G010082F00AtanDown_exact q11EdgeS002G010082F00AtanUp_exact q11EdgeS002G010082F00AtanH0_exact q11EdgeS002G010082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00AtanDown = N3.frac (60195513951) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082F00AtanUp = N3.frac (1881109811) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G010082F00AtanH0 = N3.frac (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b76d8ff1a848a9
  have hBridge7 : q11EdgeS002G010082F00AtanP6 = N3.frac (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee95009239007710
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60195513951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60195513951 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (60195513951 : Int) * (993174717750307233469226041046327951943997164632463232825657727058676784880454533144120699547688920506344588140135635385117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (59784662578119106406833010282976732868566138894337884319051440859911528599871226717098109463250787804147795639402883782857059631267267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) = N3.frac (59784662578119106406833010282976732868566138894337884319051440859911528599871226717098109463250787804147795639402883782857059631267267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60195513951 : Int) * (2263442789972134608184013918608681887560025821244152476198234824082275250813425015642669825780354466075756924675579426504556182401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) = N3.frac (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat)) = N3.frac (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((59784662578119106406833010282976732868566138894337884319051440859911528599871226717098109463250787804147795639402883782857059631267267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) - ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat))) = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((59784662578119106406833010282976732868566138894337884319051440859911528599871226717098109463250787804147795639402883782857059631267267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (136249102041057991708190728612787089072340547672622612558162039794618630632161549627210724728648066724388382182193697517163590842782696176351 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (939577888699277022623673119218711047664858165463215488973339094345850913263882176506071924755466303335876196200864450785442207414817798197455577282362297928031 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) + ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat))) = N3.frac (939577888699277022623673119218711047664858165463215488973339094345850913263882176506071924755466303335876196200864450785442207414817798197455577282362297928031) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1881109811 : Int) * 1099511627776 - (60195513951 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G010082F00AtanUp - q11EdgeS002G010082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((939577888699277022623673119218711047664858165463215488973339094345850913263882176506071924755466303335876196200864450785442207414817798197455577282362297928031 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) + ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F00AtanUp - q11EdgeS002G010082F00AtanDown)) = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082F00AtanSeries.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_552671789634d790
  have hBridge52 : q11EdgeS002G010082F00AtanSeries.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e6f4c074032da03
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) - ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat))) = q11EdgeS002G010082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanH0) + ((q11EdgeS002G010082F00AtanDown * q11EdgeS002G010082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F00AtanUp - q11EdgeS002G010082F00AtanDown)) = q11EdgeS002G010082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e165106018e7ff54 : q11EdgeS002G010082F00AtanShifted.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b89a3f8847893943 : q11EdgeS002G010082F00AtanShifted.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanShifted_exact : atanS q11EdgeS002G010082F00AtanReduced = q11EdgeS002G010082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082F00AtanReduced q11EdgeS002G010082F00AtanRatio q11EdgeS002G010082F00AtanIndex q11EdgeS002G010082F00AtanSeries q11EdgeS002G010082F00AtanShifted
    q11EdgeS002G010082F00AtanIndex_exact q11EdgeS002G010082F00AtanRatio_exact q11EdgeS002G010082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00AtanSeries.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_552671789634d790
  have hBridge5 : q11EdgeS002G010082F00AtanSeries.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e6f4c074032da03
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082F00AtanSeries.lo) = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082F00AtanSeries.hi) = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082F00AtanShifted.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e165106018e7ff54
  have hBridge17 : q11EdgeS002G010082F00AtanShifted.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89a3f8847893943
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082F00AtanSeries.lo) = q11EdgeS002G010082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082F00AtanSeries.hi) = q11EdgeS002G010082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67c836db30c89055 : q11EdgeS002G010082F00AtanPositive.lo = N3.frac (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e87df8bf2bc20d4 : q11EdgeS002G010082F00AtanPositive.hi = N3.frac (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F00AtanPositive_exact : atanP q11EdgeS002G010082F00AtanMagnitude = q11EdgeS002G010082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082F00AtanMagnitude q11EdgeS002G010082F00AtanReduced q11EdgeS002G010082F00AtanShifted q11EdgeS002G010082F00AtanPositive
    q11EdgeS002G010082F00AtanReduced_exact q11EdgeS002G010082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00AtanMagnitude = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (1 : Int) * 424561878000000000 < (7754908811711983007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7330346933711983006 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082F00AtanShifted.lo = N3.frac (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e165106018e7ff54
  have hBridge24 : q11EdgeS002G010082F00AtanShifted.hi = N3.frac (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b89a3f8847893943
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (939577888714901374118004660336775941799972962823487222677377274955900993846807162058864851684168435381708973516519384575704847562409515315730415150320280258911 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F00AtanShifted.hi) = N3.frac (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (939577888699276917711864547604057432357997133617156903271117386426439243479111534649726337991073090383618155141853073006387927125670709981490628339686242137761 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F00AtanShifted.lo) = N3.frac (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082F00AtanPositive.lo = N3.frac (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c836db30c89055
  have hBridge46 : q11EdgeS002G010082F00AtanPositive.hi = N3.frac (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e87df8bf2bc20d4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F00AtanShifted.hi) = q11EdgeS002G010082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F00AtanShifted.lo) = q11EdgeS002G010082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082F00AtanValue_exact : atanI q11EdgeS002G010082F00AtanArgument = q11EdgeS002G010082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082F00AtanArgument q11EdgeS002G010082F00AtanMagnitude q11EdgeS002G010082F00AtanPositive q11EdgeS002G010082F00AtanValue
    q11EdgeS002G010082F00AtanMagnitude_exact q11EdgeS002G010082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00AtanArgument = N3.frac (7754908811711983007) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (0 : Int) * 424561878000000000 ≤ (7754908811711983007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7754908811711983007 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F00AtanPositive.lo = N3.frac (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c836db30c89055
  have hBridge10 : q11EdgeS002G010082F00AtanPositive.hi = N3.frac (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e87df8bf2bc20d4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1666973345416 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83599929022431098390846808042115209027186481059186948749822541584042424755960572131117446602843164469074709552705125231215008121911110657876135846887192568901416527748661248 rfl
  have hInt13 : (496776151284509929914201765222114768658813079744134379958133691014454212413454082790644819973831293055830119733442886356908292707310474774878647511184690082066407589235406173 : Int) * 1099511627776 < ((1666973345416 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244066470827972702797473480610327466109699387749723836677454924362380568264147350812697889638979841661729047528463637876807639258332017186762049764809345031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G010082F00AtanPositive.lo) = N3.frac (1666973345416) 1099511627776 := root129_rdn_cert (1666973345416 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1666973345418 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83602130983887877514083226199597094084908168576470266984010182602298167132928939173188743171125608414950898076525878018330717992116946436805810969129312447319828135344603135 rfl
  have hInt17 : (496776151284807942771486995733877440386960335888750244750716082709906041547493844361426482395541469835582361743148291815138699287911684597923029142758948745756113104696232611 : Int) * 1099511627776 ≤ (1666973345418 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244064268866515923674237062452845581051977700232440518443267283344124825887178983770626593070697397715852859004642885089691929388126181407832374642567225152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G010082F00AtanPositive.hi) = N3.frac (1666973345418) 1099511627776 := root129_rup_cert (1666973345418 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082F00AtanValue.lo = N3.frac (208371668177) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G010082F00AtanValue.hi = N3.frac (833486672709) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666973345416 : Int) * 137438953472 = (208371668177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082F00AtanPositive.lo) = q11EdgeS002G010082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666973345418 : Int) * 549755813888 = (833486672709 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082F00AtanPositive.hi) = q11EdgeS002G010082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082F00 : EV := ⟨⟨((468322410509 : Rat) / 1099511627776), ((468322410513 : Rat) / 1099511627776)⟩, ⟨((585034304503 : Rat) / 549755813888), ((1170068609007 : Rat) / 1099511627776)⟩, ⟨((208371668177 : Rat) / 137438953472), ((833486672709 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G010082F00AtU_exact : edge q11EdgeS002G010082F00U q11EdgeS002G010082Y = q11EdgeS002G010082F00 := by
  refine q11Edge082_exact q11EdgeS002G010082F00U q11EdgeS002G010082Y q11EdgeS002G010082F00LogArgument q11EdgeS002G010082F00AtanArgument q11EdgeS002G010082F00LogValue q11EdgeS002G010082F00AtanValue q11EdgeS002G010082F00
    q11EdgeS002G010082F00LogArgument_exact q11EdgeS002G010082F00AtanArgument_exact q11EdgeS002G010082F00LogValue_exact q11EdgeS002G010082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F00U = N3.frac (23264726435135949021) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (23264726435135949021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23264726435135949021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082F00LogValue.lo = N3.frac (585034304503) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G010082F00LogValue.hi = N3.frac (1170068609007) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585034304503 : Int) * (549755813888 : Int) = (585034304503 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) = N3.frac (585034304503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1170068609007 : Int) * (1099511627776 : Int) = (1170068609007 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) = N3.frac (1170068609007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082F00AtanValue.lo = N3.frac (208371668177) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G010082F00AtanValue.hi = N3.frac (833486672709) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585034304503 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35278490615 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) - (1 : Rat)) = N3.frac (35278490615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (883861009686304227539812352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23264726435135949021 : Int) * (35278490615 : Int) * (883861009686304227539812352000 : Int) = (164148886640497196757293387583 : Int) * 8038669054133645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) - (1 : Rat))) = N3.frac (164148886640497196757293387583) (883861009686304227539812352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1726291034543562944413696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (208371668177 : Int) * (1726291034543562944413696 : Int) = (414687500452593545653125 : Int) * 1607733810826729 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.lo) = N3.frac (414687500452593545653125) (1726291034543562944413696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (883861009686304227539812352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1726291034543562944413696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (883861009686304227539812352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((164148886640497196757293387583 : Int) * 1726291034543562944413696 + (414687500452593545653125 : Int) * 883861009686304227539812352000) * (883861009686304227539812352000 : Int) = (376468886872225092131693387583 : Int) * 883861009686304227539812352000 * 1726291034543562944413696 := rfl
  have hBridge57 : ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.lo)) = N3.frac (376468886872225092131693387583) (883861009686304227539812352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1170068609007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70556981231 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) - (1 : Rat)) = N3.frac (70556981231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23264726435135949021 : Int) * (70556981231 : Int) * (8838610096863042275398123520000 : Int) = (1641488866428236694008069824851 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) - (1 : Rat))) = N3.frac (1641488866428236694008069824851) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (833486672709 : Int) * (6905164138174251777654784 : Int) = (1658750001812364316415625 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.hi) = N3.frac (1658750001812364316415625) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1641488866428236694008069824851 : Int) * 6905164138174251777654784 + (1658750001812364316415625 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (3764688868748063019020069824851 : Int) * 8838610096863042275398123520000 * 6905164138174251777654784 := rfl
  have hBridge77 : ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.hi)) = N3.frac (3764688868748063019020069824851) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (883861009686304227539812352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (468322410509 : Int) * 883861009686304227539812352000 ≤ (376468886872225092131693387583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690414607827622886547189137408 rfl
  have hInt80 : (376468886872225092131693387583 : Int) * 1099511627776 < ((468322410509 : Int)+1) * 883861009686304227539812352000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193446401858681340992623214591 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.lo))) = N3.frac (468322410509) 1099511627776 := root129_rdn_cert (468322410509 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((468322410513 : Int)-1) * 8838610096863042275398123520000 < (3764688868748063019020069824851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8769017349575260167179784421375 rfl
  have hInt84 : (3764688868748063019020069824851 : Int) * 1099511627776 ≤ (468322410513 : Int) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69592747287782108218339098624 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.hi))) = N3.frac (468322410513) 1099511627776 := root129_rup_cert (468322410513 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082F00.g.lo = N3.frac (468322410509) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (468322410509 : Int) * 1099511627776 = (468322410509 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.lo))) = q11EdgeS002G010082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082F00.g.hi = N3.frac (468322410513) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (468322410513 : Int) * 1099511627776 = (468322410513 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F00AtanValue.hi))) = q11EdgeS002G010082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082F00.l.lo = N3.frac (585034304503) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585034304503 : Int) * 549755813888 = (585034304503 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.lo) = q11EdgeS002G010082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082F00.l.hi = N3.frac (1170068609007) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1170068609007 : Int) * 1099511627776 = (1170068609007 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F00LogValue.hi) = q11EdgeS002G010082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082F00.a.lo = N3.frac (208371668177) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208371668177 : Int) * 137438953472 = (208371668177 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G010082F00AtanValue.lo = q11EdgeS002G010082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082F00.a.hi = N3.frac (833486672709) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833486672709 : Int) * 549755813888 = (833486672709 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G010082F00AtanValue.hi = q11EdgeS002G010082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082F00_exact : edge (q11EdgeS002G010082X + frequencyEdge 0) q11EdgeS002G010082Y = q11EdgeS002G010082F00 := by
  rw [q11EdgeS002G010082F00U_exact]
  exact q11EdgeS002G010082F00AtU_exact

end Li2Lean.P0.Q11Data
end
