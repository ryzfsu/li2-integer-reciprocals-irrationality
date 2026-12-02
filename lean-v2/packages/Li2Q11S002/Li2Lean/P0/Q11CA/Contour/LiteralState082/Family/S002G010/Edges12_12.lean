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
def q11EdgeS002G010082F03U : Rat := ((47380733597536884021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082F03LogArgument : Rat := ((2246556191335018457908262551526005128441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082F03AtanArgument : Rat := ((15793577865845628007 : Rat) / 424561878000000000)
theorem q11EdgeS002G010082F03U_exact : q11EdgeS002G010082X + frequencyEdge 3 = q11EdgeS002G010082F03U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 2 + (7 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (47380733597536884021 : Int) * 8038669054133645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G010082X + frequencyEdge 3) = N3.frac (47380733597536884021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082F03U = N3.frac (47380733597536884021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47380733597536884021 : Int) * 8038669054133645000 = (47380733597536884021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X + frequencyEdge 3) = q11EdgeS002G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082F03LogArgument_exact : q11EdgeS002G010082F03U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082F03LogArgument := by
  have hBridge1 : q11EdgeS002G010082F03U = N3.frac (47380733597536884021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47380733597536884021 : Int) * (47380733597536884021 : Int) * (64620200161885910767461520986025000000 : Int) = (2244933916240760475952262551526005128441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082F03U * q11EdgeS002G010082F03U) = N3.frac (2244933916240760475952262551526005128441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03U ^ 2) = (q11EdgeS002G010082F03U * q11EdgeS002G010082F03U) := pow_two q11EdgeS002G010082F03U
  have hBridge8 : (q11EdgeS002G010082F03U ^ 2) = N3.frac (2244933916240760475952262551526005128441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2244933916240760475952262551526005128441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082F03U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082F03LogArgument = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 = (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082F03U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082F03AtanArgument_exact : q11EdgeS002G010082F03U / q11EdgeS002G010082Y = q11EdgeS002G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G010082F03U = N3.frac (47380733597536884021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47380733597536884021 : Int) * 1607733810826729 * (424561878000000000 : Int) = (15793577865845628007 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082F03U / q11EdgeS002G010082Y) = N3.frac (15793577865845628007) (424561878000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082F03AtanArgument = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hInt10 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15793577865845628007 : Int) * 424561878000000000 = (15793577865845628007 : Int) * 424561878000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082F03U / q11EdgeS002G010082Y) = q11EdgeS002G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082F03LogK : Int := 5
def q11EdgeS002G010082F03LogDown : Rat := ((2333075935 : Rat) / 2147483648)
def q11EdgeS002G010082F03LogUp : Rat := ((1194534878721 : Rat) / 1099511627776)
def q11EdgeS002G010082F03LogY : Rat := ((185592287 : Rat) / 4480559583)
theorem q11EdgeS002G010082F03LogK_exact : logRed q11EdgeS002G010082F03LogArgument = q11EdgeS002G010082F03LogK := by
  have hBridge1 : q11EdgeS002G010082F03LogArgument = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-780416821082304232918616654408318839 : Int) * 2246556191335018457908262551526005128441 + (27131612666507038168034130694822609963 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082F03LogArgument.num = (2246556191335018457908262551526005128441 : Int) ∧ q11EdgeS002G010082F03LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-780416821082304232918616654408318839) (27131612666507038168034130694822609963) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2246556191335018457908262551526005128441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2246556191335018457908262551526005128441 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2246556191335018457908262551526005128441 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2246556191335018457908262551526005128441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082F03LogArgument / pow2z (5 : Int)) = N3.frac (2246556191335018457908262551526005128441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (2246556191335018457908262551526005128441 : Int) * 3 ≤ (4 : Int) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1531717046716341204510287031633184614677 rfl
  have hBridge42 : (q11EdgeS002G010082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2067846405180349144558768671552800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067846405180349144558768671552799999999 rfl
  have hInt45 : (2 : Int) * 2067846405180349144558768671552800000000 ≤ (2246556191335018457908262551526005128441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2603975763644357084607250311472415385323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2246556191335018457908262551526005128441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G010082F03LogDown_exact : rdn (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK) = q11EdgeS002G010082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogArgument = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067846405180349144558768671552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2246556191335018457908262551526005128441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK) = N3.frac (2246556191335018457908262551526005128441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067846405180349144558768671552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194534878720 : Int) * 2067846405180349144558768671552800000000 ≤ (2246556191335018457908262551526005128441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1320706082954615122481509490271863177216 rfl
  have hInt18 : (2246556191335018457908262551526005128441 : Int) * 1099511627776 < ((1194534878720 : Int)+1) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747140322225734022077259181280936822783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK)) = N3.frac (1194534878720) 1099511627776 := root129_rdn_cert (1194534878720 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F03LogDown = N3.frac (2333075935) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194534878720 : Int) * 2147483648 = (2333075935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK)) = q11EdgeS002G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F03LogUp_exact : rup (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK) = q11EdgeS002G010082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogArgument = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067846405180349144558768671552800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2246556191335018457908262551526005128441 : Int) * 1 * (2067846405180349144558768671552800000000 : Int) = (2246556191335018457908262551526005128441 : Int) * 64620200161885910767461520986025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK) = N3.frac (2246556191335018457908262551526005128441) (2067846405180349144558768671552800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2067846405180349144558768671552800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194534878721 : Int)-1) * 2067846405180349144558768671552800000000 < (2246556191335018457908262551526005128441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320706082954615122481509490271863177215 rfl
  have hInt18 : (2246556191335018457908262551526005128441 : Int) * 1099511627776 ≤ (1194534878721 : Int) * 2067846405180349144558768671552800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747140322225734022077259181280936822784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK)) = N3.frac (1194534878721) 1099511627776 := root129_rup_cert (1194534878721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F03LogUp = N3.frac (1194534878721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194534878721 : Int) * 1099511627776 = (1194534878721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082F03LogArgument / pow2z q11EdgeS002G010082F03LogK)) = q11EdgeS002G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F03LogY_exact : logCoordinate q11EdgeS002G010082F03LogDown = q11EdgeS002G010082F03LogY := by
  have hBridge1 : q11EdgeS002G010082F03LogDown = N3.frac (2333075935) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2333075935 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (185592287 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082F03LogDown - (1 : Rat)) = N3.frac (185592287) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((2333075935 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (4480559583 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082F03LogDown + (1 : Rat)) = N3.frac (4480559583) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185592287 : Int) * 2147483648 * (4480559583 : Int) = (185592287 : Int) * 2147483648 * (4480559583 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082F03LogDown - (1 : Rat)) / (q11EdgeS002G010082F03LogDown + (1 : Rat))) = N3.frac (185592287) (4480559583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082F03LogDown = ((q11EdgeS002G010082F03LogDown - (1 : Rat)) / (q11EdgeS002G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082F03LogDown = N3.frac (185592287) (4480559583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt23 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185592287 : Int) * 4480559583 = (185592287 : Int) * 4480559583 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082F03LogDown = q11EdgeS002G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082F03LogH0 : Rat := ((418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436 : Rat) / 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955)
def q11EdgeS002G010082F03LogH1 : Rat := ((6955425127784309274398376486707278570855668418374204185903778123068456012818649 : Rat) / 20844790314803885614832851483288539784422966762382403801692077484300727684183595)
def q11EdgeS002G010082F03LogH2 : Rat := ((207919701008196329248657625194210695444880351487143266837536 : Rat) / 1038324297133524252379612641456034877123835161079720409877355)
def q11EdgeS002G010082F03LogH3 : Rat := ((1479723054377490732161331421973430806077 : Rat) / 10344237862178470459981423129668966784239)
def q11EdgeS002G010082F03LogH4 : Rat := ((8190353941403314300 : Rat) / 73609851981648157593)
def q11EdgeS002G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F03LogP1 : Rat := ((34444496993890369 : Rat) / 20075414176813133889)
def q11EdgeS002G010082F03LogP2 : Rat := ((1186423373162122666736113590956161 : Rat) / 403022254370589758181094407649440264321)
def q11EdgeS002G010082F03LogP3 : Rat := ((40865756310364005688228191704855086281189919113409 : Rat) / 8090838678962526641919059543813258782783131125296522674369)
def q11EdgeS002G010082F03LogP4 : Rat := ((1407600420385389371243913334056330609733261839680826313570223857921 : Rat) / 162426937517952355440255985584066543774724416330252497156042162215330345591041)
def q11EdgeS002G010082F03LogP5 : Rat := ((48484088448563363877643252253540956050901594997625464648459628412483950377706262849 : Rat) / 3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449)
def q11EdgeS002G010082F03LogP6 : Rat := ((1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281 : Rat) / 65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161)
theorem q11EdgeS002G010082F03LogH6_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 6 0 = q11EdgeS002G010082F03LogH6 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082F03LogH5_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 5 1 = q11EdgeS002G010082F03LogH5 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20075414176813133889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH6)) = q11EdgeS002G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 5 0 q11EdgeS002G010082F03LogH6 q11EdgeS002G010082F03LogH5 q11EdgeS002G010082F03LogH6_exact hBridge32
theorem q11EdgeS002G010082F03LogH4_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 4 2 = q11EdgeS002G010082F03LogH4 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH4 = N3.frac (8190353941403314300) (73609851981648157593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (220829555944944472779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (1 : Int) * (220829555944944472779 : Int) = (34444496993890369 : Int) * 20075414176813133889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH5) = N3.frac (34444496993890369) (220829555944944472779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (220829555944944472779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73609851981648157593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 220829555944944472779 + (34444496993890369 : Int) * 9) * (73609851981648157593 : Int) = (8190353941403314300 : Int) * 9 * 220829555944944472779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH5)) = N3.frac (8190353941403314300) (73609851981648157593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73609851981648157593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73609851981648157593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8190353941403314300 : Int) * 73609851981648157593 = (8190353941403314300 : Int) * 73609851981648157593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH5)) = q11EdgeS002G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 4 1 q11EdgeS002G010082F03LogH5 q11EdgeS002G010082F03LogH4 q11EdgeS002G010082F03LogH5_exact hBridge32
theorem q11EdgeS002G010082F03LogH3_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 3 3 = q11EdgeS002G010082F03LogH3 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH3 = N3.frac (1479723054377490732161331421973430806077) (10344237862178470459981423129668966784239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH4 = N3.frac (8190353941403314300) (73609851981648157593) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73609851981648157593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1477748266025495779997346161381280969177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (8190353941403314300 : Int) * (1477748266025495779997346161381280969177 : Int) = (282112621713564594855037227449976700 : Int) * 20075414176813133889 * 73609851981648157593 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH4) = N3.frac (282112621713564594855037227449976700) (1477748266025495779997346161381280969177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1477748266025495779997346161381280969177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10344237862178470459981423129668966784239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1477748266025495779997346161381280969177 + (282112621713564594855037227449976700 : Int) * 7) * (10344237862178470459981423129668966784239 : Int) = (1479723054377490732161331421973430806077 : Int) * 7 * 1477748266025495779997346161381280969177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH4)) = N3.frac (1479723054377490732161331421973430806077) (10344237862178470459981423129668966784239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10344237862178470459981423129668966784239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10344237862178470459981423129668966784239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1479723054377490732161331421973430806077 : Int) * 10344237862178470459981423129668966784239 = (1479723054377490732161331421973430806077 : Int) * 10344237862178470459981423129668966784239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH4)) = q11EdgeS002G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 3 2 q11EdgeS002G010082F03LogH4 q11EdgeS002G010082F03LogH3 q11EdgeS002G010082F03LogH4_exact hBridge32
theorem q11EdgeS002G010082F03LogH2_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 2 4 = q11EdgeS002G010082F03LogH2 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH2 = N3.frac (207919701008196329248657625194210695444880351487143266837536) (1038324297133524252379612641456034877123835161079720409877355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH3 = N3.frac (1479723054377490732161331421973430806077) (10344237862178470459981423129668966784239) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10344237862178470459981423129668966784239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207664859426704850475922528291206975424767032215944081975471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (1479723054377490732161331421973430806077 : Int) * (207664859426704850475922528291206975424767032215944081975471 : Int) = (50968316298295754547019380600744004022663854239836972413 : Int) * 20075414176813133889 * 10344237862178470459981423129668966784239 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH3) = N3.frac (50968316298295754547019380600744004022663854239836972413) (207664859426704850475922528291206975424767032215944081975471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207664859426704850475922528291206975424767032215944081975471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1038324297133524252379612641456034877123835161079720409877355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207664859426704850475922528291206975424767032215944081975471 + (50968316298295754547019380600744004022663854239836972413 : Int) * 5) * (1038324297133524252379612641456034877123835161079720409877355 : Int) = (207919701008196329248657625194210695444880351487143266837536 : Int) * 5 * 207664859426704850475922528291206975424767032215944081975471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH3)) = N3.frac (207919701008196329248657625194210695444880351487143266837536) (1038324297133524252379612641456034877123835161079720409877355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1038324297133524252379612641456034877123835161079720409877355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1038324297133524252379612641456034877123835161079720409877355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207919701008196329248657625194210695444880351487143266837536 : Int) * 1038324297133524252379612641456034877123835161079720409877355 = (207919701008196329248657625194210695444880351487143266837536 : Int) * 1038324297133524252379612641456034877123835161079720409877355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH3)) = q11EdgeS002G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 2 3 q11EdgeS002G010082F03LogH3 q11EdgeS002G010082F03LogH2 q11EdgeS002G010082F03LogH3_exact hBridge32
theorem q11EdgeS002G010082F03LogH1_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 1 5 = q11EdgeS002G010082F03LogH1 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH1 = N3.frac (6955425127784309274398376486707278570855668418374204185903778123068456012818649) (20844790314803885614832851483288539784422966762382403801692077484300727684183595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH2 = N3.frac (207919701008196329248657625194210695444880351487143266837536) (1038324297133524252379612641456034877123835161079720409877355) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1038324297133524252379612641456034877123835161079720409877355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (207919701008196329248657625194210695444880351487143266837536 : Int) * (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) = (7161689516347402787425992277765309381346164246736252006418961634880118090784 : Int) * 20075414176813133889 * 1038324297133524252379612641456034877123835161079720409877355 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH2) = N3.frac (7161689516347402787425992277765309381346164246736252006418961634880118090784) (20844790314803885614832851483288539784422966762382403801692077484300727684183595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20844790314803885614832851483288539784422966762382403801692077484300727684183595 + (7161689516347402787425992277765309381346164246736252006418961634880118090784 : Int) * 3) * (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) = (6955425127784309274398376486707278570855668418374204185903778123068456012818649 : Int) * 3 * 20844790314803885614832851483288539784422966762382403801692077484300727684183595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH2)) = N3.frac (6955425127784309274398376486707278570855668418374204185903778123068456012818649) (20844790314803885614832851483288539784422966762382403801692077484300727684183595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6955425127784309274398376486707278570855668418374204185903778123068456012818649 : Int) * 20844790314803885614832851483288539784422966762382403801692077484300727684183595 = (6955425127784309274398376486707278570855668418374204185903778123068456012818649 : Int) * 20844790314803885614832851483288539784422966762382403801692077484300727684183595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH2)) = q11EdgeS002G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 1 4 q11EdgeS002G010082F03LogH2 q11EdgeS002G010082F03LogH1 q11EdgeS002G010082F03LogH2_exact hBridge32
theorem q11EdgeS002G010082F03LogH0_exact : hsum (q11EdgeS002G010082F03LogY ^ 2) 0 6 = q11EdgeS002G010082F03LogH0 := by
  have hBridge1 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt2 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge6 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge8 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F03LogH0 = N3.frac (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436) (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F03LogH1 = N3.frac (6955425127784309274398376486707278570855668418374204185903778123068456012818649) (20844790314803885614832851483288539784422966762382403801692077484300727684183595) := rfl
  have hInt19 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20844790314803885614832851483288539784422966762382403801692077484300727684183595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34444496993890369 : Int) * (6955425127784309274398376486707278570855668418374204185903778123068456012818649 : Int) * (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) = (239576119905196176470197078444807569279144481187549532664130120354169578090343063046499784691481 : Int) * 20075414176813133889 * 20844790314803885614832851483288539784422966762382403801692077484300727684183595 := rfl
  have hBridge23 : ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH1) = N3.frac (239576119905196176470197078444807569279144481187549532664130120354169578090343063046499784691481) (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 + (239576119905196176470197078444807569279144481187549532664130120354169578090343063046499784691481 : Int) * 1) * (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) = (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436 : Int) * 1 * 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH1)) = N3.frac (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436) (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436 : Int) * 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 = (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436 : Int) * 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F03LogY ^ 2) * q11EdgeS002G010082F03LogH1)) = q11EdgeS002G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 0 5 q11EdgeS002G010082F03LogH1 q11EdgeS002G010082F03LogH0 q11EdgeS002G010082F03LogH1_exact hBridge32
theorem q11EdgeS002G010082F03LogP0_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F03LogP0 := by
  have hBridge1 : q11EdgeS002G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082F03LogP1_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F03LogP1 := by
  have hBridge1 : q11EdgeS002G010082F03LogP1 = N3.frac (34444496993890369) (20075414176813133889) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34444496993890369 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 1 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP0 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34444496993890369 : Int) * 20075414176813133889 = (34444496993890369 : Int) * 20075414176813133889 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP0 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 0 q11EdgeS002G010082F03LogP0 q11EdgeS002G010082F03LogP1 q11EdgeS002G010082F03LogP0_exact hBridge19
theorem q11EdgeS002G010082F03LogP2_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F03LogP2 := by
  have hBridge1 : q11EdgeS002G010082F03LogP2 = N3.frac (1186423373162122666736113590956161) (403022254370589758181094407649440264321) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP1 = N3.frac (34444496993890369) (20075414176813133889) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (403022254370589758181094407649440264321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34444496993890369 : Int) * (34444496993890369 : Int) * (403022254370589758181094407649440264321 : Int) = (1186423373162122666736113590956161 : Int) * 20075414176813133889 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP1 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (1186423373162122666736113590956161) (403022254370589758181094407649440264321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (403022254370589758181094407649440264321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (403022254370589758181094407649440264321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1186423373162122666736113590956161 : Int) * 403022254370589758181094407649440264321 = (1186423373162122666736113590956161 : Int) * 403022254370589758181094407649440264321 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP1 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 1 q11EdgeS002G010082F03LogP1 q11EdgeS002G010082F03LogP2 q11EdgeS002G010082F03LogP1_exact hBridge19
theorem q11EdgeS002G010082F03LogP3_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F03LogP3 := by
  have hBridge1 : q11EdgeS002G010082F03LogP3 = N3.frac (40865756310364005688228191704855086281189919113409) (8090838678962526641919059543813258782783131125296522674369) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP2 = N3.frac (1186423373162122666736113590956161) (403022254370589758181094407649440264321) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (403022254370589758181094407649440264321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8090838678962526641919059543813258782783131125296522674369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1186423373162122666736113590956161 : Int) * (34444496993890369 : Int) * (8090838678962526641919059543813258782783131125296522674369 : Int) = (40865756310364005688228191704855086281189919113409 : Int) * 403022254370589758181094407649440264321 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP2 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (40865756310364005688228191704855086281189919113409) (8090838678962526641919059543813258782783131125296522674369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8090838678962526641919059543813258782783131125296522674369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8090838678962526641919059543813258782783131125296522674369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40865756310364005688228191704855086281189919113409 : Int) * 8090838678962526641919059543813258782783131125296522674369 = (40865756310364005688228191704855086281189919113409 : Int) * 8090838678962526641919059543813258782783131125296522674369 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP2 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 2 q11EdgeS002G010082F03LogP2 q11EdgeS002G010082F03LogP3 q11EdgeS002G010082F03LogP2_exact hBridge19
theorem q11EdgeS002G010082F03LogP4_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F03LogP4 := by
  have hBridge1 : q11EdgeS002G010082F03LogP4 = N3.frac (1407600420385389371243913334056330609733261839680826313570223857921) (162426937517952355440255985584066543774724416330252497156042162215330345591041) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP3 = N3.frac (40865756310364005688228191704855086281189919113409) (8090838678962526641919059543813258782783131125296522674369) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (8090838678962526641919059543813258782783131125296522674369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162426937517952355440255985584066543774724416330252497156042162215330345591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40865756310364005688228191704855086281189919113409 : Int) * (34444496993890369 : Int) * (162426937517952355440255985584066543774724416330252497156042162215330345591041 : Int) = (1407600420385389371243913334056330609733261839680826313570223857921 : Int) * 8090838678962526641919059543813258782783131125296522674369 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP3 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (1407600420385389371243913334056330609733261839680826313570223857921) (162426937517952355440255985584066543774724416330252497156042162215330345591041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162426937517952355440255985584066543774724416330252497156042162215330345591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162426937517952355440255985584066543774724416330252497156042162215330345591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1407600420385389371243913334056330609733261839680826313570223857921 : Int) * 162426937517952355440255985584066543774724416330252497156042162215330345591041 = (1407600420385389371243913334056330609733261839680826313570223857921 : Int) * 162426937517952355440255985584066543774724416330252497156042162215330345591041 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP3 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 3 q11EdgeS002G010082F03LogP3 q11EdgeS002G010082F03LogP4 q11EdgeS002G010082F03LogP3_exact hBridge19
theorem q11EdgeS002G010082F03LogP5_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F03LogP5 := by
  have hBridge1 : q11EdgeS002G010082F03LogP5 = N3.frac (48484088448563363877643252253540956050901594997625464648459628412483950377706262849) (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP4 = N3.frac (1407600420385389371243913334056330609733261839680826313570223857921) (162426937517952355440255985584066543774724416330252497156042162215330345591041) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (162426937517952355440255985584066543774724416330252497156042162215330345591041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1407600420385389371243913334056330609733261839680826313570223857921 : Int) * (34444496993890369 : Int) * (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 : Int) = (48484088448563363877643252253540956050901594997625464648459628412483950377706262849 : Int) * 162426937517952355440255985584066543774724416330252497156042162215330345591041 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP4 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (48484088448563363877643252253540956050901594997625464648459628412483950377706262849) (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48484088448563363877643252253540956050901594997625464648459628412483950377706262849 : Int) * 3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 = (48484088448563363877643252253540956050901594997625464648459628412483950377706262849 : Int) * 3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP4 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 4 q11EdgeS002G010082F03LogP4 q11EdgeS002G010082F03LogP5 q11EdgeS002G010082F03LogP4_exact hBridge19
theorem q11EdgeS002G010082F03LogP6_exact : (q11EdgeS002G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F03LogP6 := by
  have hBridge1 : q11EdgeS002G010082F03LogP6 = N3.frac (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281) (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161) := rfl
  have hBridge2 : q11EdgeS002G010082F03LogP5 = N3.frac (48484088448563363877643252253540956050901594997625464648459628412483950377706262849) (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449) := rfl
  have hBridge3 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hInt4 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge8 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge10 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge9.trans hBridge8
  have hInt11 : (3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48484088448563363877643252253540956050901594997625464648459628412483950377706262849 : Int) * (34444496993890369 : Int) * (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 : Int) = (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281 : Int) * 3260788044144241818280238340159066789335927063264007283619681828755788387611484009327373171888449 * 20075414176813133889 := rfl
  have hBridge15 : (q11EdgeS002G010082F03LogP5 * (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281) (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281 : Int) * 65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 = (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281 : Int) * 65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 := rfl
  have hBridge19 : (q11EdgeS002G010082F03LogP5 * (q11EdgeS002G010082F03LogY ^ 2)) = q11EdgeS002G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03LogY ^ 2) 5 q11EdgeS002G010082F03LogP5 q11EdgeS002G010082F03LogP6 q11EdgeS002G010082F03LogP5_exact hBridge19
def q11EdgeS002G010082F03LogPositive : QI := ⟨((3901756300725 : Rat) / 1099511627776), ((3901756300727 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082F03LogPositive_exact : logPos q11EdgeS002G010082F03LogArgument q11EdgeS002G010082F03LogK = q11EdgeS002G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082F03LogArgument q11EdgeS002G010082F03LogK q11EdgeS002G010082F03LogDown q11EdgeS002G010082F03LogUp q11EdgeS002G010082F03LogY q11EdgeS002G010082F03LogH0 q11EdgeS002G010082F03LogP6 q11EdgeS002G010082F03LogPositive
    q11EdgeS002G010082F03LogDown_exact q11EdgeS002G010082F03LogUp_exact q11EdgeS002G010082F03LogY_exact q11EdgeS002G010082F03LogH0_exact q11EdgeS002G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03LogDown = N3.frac (2333075935) (2147483648) := rfl
  have hBridge5 : q11EdgeS002G010082F03LogUp = N3.frac (1194534878721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082F03LogY = N3.frac (185592287) (4480559583) := rfl
  have hBridge7 : q11EdgeS002G010082F03LogH0 = N3.frac (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436) (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955) := rfl
  have hBridge8 : q11EdgeS002G010082F03LogP6 = N3.frac (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281) (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (2333075935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333075934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (4480559583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4480559582 rfl
  have hInt15 : (0 : Int) * 4480559583 ≤ (185592287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185592287 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185592287 : Int) * (418707375118416229522434117398858378867389784266735150930523298144013679321564124260059390177042436 : Int) * (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) = (77708859331993763854985465654880617723111339782499994684485997009330354104573694238576604978782640593291132 : Int) * 4480559583 * 418467798998511033345963920320413571298110639785547601397859168023659509743473781197012890392350955 := rfl
  have hBridge21 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0) = N3.frac (77708859331993763854985465654880617723111339782499994684485997009330354104573694238576604978782640593291132) (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77708859331993763854985465654880617723111339782499994684485997009330354104573694238576604978782640593291132 : Int) * (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) = (155417718663987527709970931309761235446222679564999989368971994018660708209147388477153209957565281186582264 : Int) * 1 * 1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) = N3.frac (155417718663987527709970931309761235446222679564999989368971994018660708209147388477153209957565281186582264) (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (293304915207882080179800262989328862690504985507728516857767423847004621783276996313311931030776525923535834432139456268576863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185592287 : Int) * (1670010038818055551601306735906205279163358151332699361460536260269285143335659507353496060603601281 : Int) * (293304915207882080179800262989328862690504985507728516857767423847004621783276996313311931030776525923535834432139456268576863 : Int) = (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 4480559583 * 65461670528996083251014823741342681010945722648975766752518024453867556521070595104127629013337132966664944009548161 := rfl
  have hBridge31 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) = N3.frac (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647) (293304915207882080179800262989328862690504985507728516857767423847004621783276996313311931030776525923535834432139456268576863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4480559583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185592287 : Int) * (185592287 : Int) * (20075414176813133889 : Int) = (34444496993890369 : Int) * 4480559583 * 4480559583 := rfl
  have hBridge36 : (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) = N3.frac (34444496993890369) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G010082F03LogY ^ 2) = (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogY) := pow_two q11EdgeS002G010082F03LogY
  have hBridge38 : (q11EdgeS002G010082F03LogY ^ 2) = N3.frac (34444496993890369) (20075414176813133889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20075414176813133889 - (34444496993890369 : Int) * 1) * (20075414176813133889 : Int) = (20040969679819243520 : Int) * 1 * 20075414176813133889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2)) = N3.frac (20040969679819243520) (20075414176813133889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (293304915207882080179800262989328862690504985507728516857767423847004621783276996313311931030776525923535834432139456268576863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20075414176813133889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (292801675763794310897483905167956883001452866125296036319863544269705132886216783007219410813502053971427769406343371124899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20040969679819243520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 20075414176813133889 * (292801675763794310897483905167956883001452866125296036319863544269705132886216783007219410813502053971427769406343371124899840 : Int) = (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 293304915207882080179800262989328862690504985507728516857767423847004621783276996313311931030776525923535834432139456268576863 * (20040969679819243520 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))) = N3.frac (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647) (292801675763794310897483905167956883001452866125296036319863544269705132886216783007219410813502053971427769406343371124899840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (292801675763794310897483905167956883001452866125296036319863544269705132886216783007219410813502053971427769406343371124899840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * (146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 : Int) = (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 1 * 292801675763794310897483905167956883001452866125296036319863544269705132886216783007219410813502053971427769406343371124899840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2)))) = N3.frac (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647) (146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G010082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G010082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1194534878721 : Int) * 2147483648 - (2333075935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge70 : (q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194534878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2333075935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 2147483648 * (1194534878720 : Int) = (1 : Int) * 1099511627776 * (2333075935 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) / q11EdgeS002G010082F03LogDown) = N3.frac (1) (1194534878720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((155417718663987527709970931309761235446222679564999989368971994018660708209147388477153209957565281186582264 : Int) * 146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 - (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765) * (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) = (186883307247099078685610145562345564663384294365648705245796441185837173909898339068517445719382034739059117036275903679173193 : Int) * 1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 * 146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) = N3.frac (186883307247099078685610145562345564663384294365648705245796441185837173909898339068517445719382034739059117036275903679173193) (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((186883307247099078685610145562345564663384294365648705245796441185837173909898339068517445719382034739059117036275903679173193 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768) * (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Int) = (763000255963783172370712665857893274018963226939716204227944262118251147736597147359029030667533744466710520066725674621515050524035359772153 : Int) * 2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogK : Rat) * L2.lo)) = N3.frac (763000255963783172370712665857893274018963226939716204227944262118251147736597147359029030667533744466710520066725674621515050524035359772153) (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((155417718663987527709970931309761235446222679564999989368971994018660708209147388477153209957565281186582264 : Int) * 146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 + (309940982417201706714733029305337655251401085905927772376900584789803865606787856623028651332912962176919647 : Int) * 1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765) * (11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840 : Int) = (934416536235495441158962020060790657385807984850242434944749435442062815592181752972382532042240093641707890449975693641491603 : Int) * 1874969906979696413189491197563877457403003376885396370345842090972814787110203322051521317021976701324451765 * 146400837881897155448741952583978441500726433062648018159931772134852566443108391503609705406751026985713884703171685562449920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) = N3.frac (934416536235495441158962020060790657385807984850242434944749435442062815592181752972382532042240093641707890449975693641491603) (11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194534878720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((934416536235495441158962020060790657385807984850242434944749435442062815592181752972382532042240093641707890449975693641491603 : Int) * 1194534878720 + (1 : Int) * 11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840) * (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) = (186883307248986494739166300472468452042259267724071346191114029217467054366164904423157020224726574904198508881900407528877495 : Int) * 11272864516906080969553130348966339995555935345823897398314746454383647616119346145777947316319829077899969122144219788308643840 * 1194534878720 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) / q11EdgeS002G010082F03LogDown)) = N3.frac (186883307248986494739166300472468452042259267724071346191114029217467054366164904423157020224726574904198508881900407528877495) (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((186883307248986494739166300472468452042259267724071346191114029217467054366164904423157020224726574904198508881900407528877495 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768) * (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Int) = (763000255963963170393252664811429209263373560926703220995529398853924458765514585084956690858255626935021576123887419018449967127328227412487 : Int) * 2254572903381216193910626069793267999111187069164779479662949290876729523223869229155589463263965815579993824428843957661728768 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) / q11EdgeS002G010082F03LogDown)) + ((q11EdgeS002G010082F03LogK : Rat) * L2.hi)) = N3.frac (763000255963963170393252664811429209263373560926703220995529398853924458765514585084956690858255626935021576123887419018449967127328227412487) (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901756300725 : Int) * 215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 ≤ (763000255963783172370712665857893274018963226939716204227944262118251147736597147359029030667533744466710520066725674621515050524035359772153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21523015939914141705317136887934206386236793719511835122787102871078901898951967018439978685624564503119741899510193285000235261733506121728 rfl
  have hInt114 : (763000255963783172370712665857893274018963226939716204227944262118251147736597147359029030667533744466710520066725674621515050524035359772153 : Int) * 1099511627776 < ((3901756300725 : Int)+1) * 215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193489811302099426592128739213871289744819712357756715717871971042183419880668130061370112644328230104042144738067241031799764738266493878271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogK : Rat) * L2.lo))) = N3.frac (3901756300725) 1099511627776 := root129_rdn_cert (3901756300725 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901756300727 : Int)-1) * 215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 < (763000255963963170393252664811429209263373560926703220995529398853924458765514585084956690858255626935021576123887419018449967127328227412487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4420107457315960879504012278263437563091095547982849185825285722361941265165285862241492591317752803451939651490378585549976136285958438911 rfl
  have hInt118 : (763000255963963170393252664811429209263373560926703220995529398853924458765514585084956690858255626935021576123887419018449967127328227412487 : Int) * 1099511627776 ≤ (3901756300727 : Int) * 215012827242013568297445876101805496131056506077268550840659073913262321779620097079810091329952794607161886637577434316800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210592719784697607417941863823542058567965410529285701654833788190900380514454811217568598738635041803709946986087055731250023863714041561088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) / q11EdgeS002G010082F03LogDown)) + ((q11EdgeS002G010082F03LogK : Rat) * L2.hi))) = N3.frac (3901756300727) 1099511627776 := root129_rup_cert (3901756300727 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G010082F03LogPositive.lo = N3.frac (3901756300725) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G010082F03LogPositive.hi = N3.frac (3901756300727) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901756300725 : Int) * 1099511627776 = (3901756300725 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogK : Rat) * L2.lo))) = q11EdgeS002G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901756300727 : Int) * 1099511627776 = (3901756300727 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082F03LogY * q11EdgeS002G010082F03LogP6) / ((1 : Rat) - (q11EdgeS002G010082F03LogY ^ 2))))) + ((q11EdgeS002G010082F03LogUp - q11EdgeS002G010082F03LogDown) / q11EdgeS002G010082F03LogDown)) + ((q11EdgeS002G010082F03LogK : Rat) * L2.hi))) = q11EdgeS002G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G010082F03LogValue : QI := ⟨((3901756300725 : Rat) / 1099511627776), ((3901756300727 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082F03LogValue_exact : logI q11EdgeS002G010082F03LogArgument = q11EdgeS002G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082F03LogArgument q11EdgeS002G010082F03LogK q11EdgeS002G010082F03LogPositive q11EdgeS002G010082F03LogValue q11EdgeS002G010082F03LogK_exact q11EdgeS002G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03LogArgument = N3.frac (2246556191335018457908262551526005128441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (2246556191335018457908262551526005128441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2246556191335018457908262551526005128440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F03LogPositive.lo = N3.frac (3901756300725) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082F03LogPositive.hi = N3.frac (3901756300727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082F03LogValue.lo = N3.frac (3901756300725) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082F03LogValue.hi = N3.frac (3901756300727) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901756300725 : Int) * 1099511627776 = (3901756300725 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082F03LogPositive.lo = q11EdgeS002G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901756300727 : Int) * 1099511627776 = (3901756300727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082F03LogPositive.hi = q11EdgeS002G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082F03AtanMagnitude : Rat := ((15793577865845628007 : Rat) / 424561878000000000)
def q11EdgeS002G010082F03AtanReduced : Rat := ((424561878000000000 : Rat) / 15793577865845628007)
def q11EdgeS002G010082F03AtanRatio : Rat := ((424561878000000000 : Rat) / 15793577865845628007)
def q11EdgeS002G010082F03AtanDown : Rat := ((14778498119 : Rat) / 549755813888)
def q11EdgeS002G010082F03AtanUp : Rat := ((29556996239 : Rat) / 1099511627776)
def q11EdgeS002G010082F03AtanIndex : Nat := 0
theorem q11EdgeS002G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082F03AtanArgument = q11EdgeS002G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082F03AtanArgument = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (0 : Int) * 424561878000000000 ≤ (15793577865845628007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15793577865845628007 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082F03AtanMagnitude = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15793577865845628007 : Int) * 424561878000000000 = (15793577865845628007 : Int) * 424561878000000000 := rfl
  have hBridge11 : q11EdgeS002G010082F03AtanArgument = q11EdgeS002G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082F03AtanMagnitude = q11EdgeS002G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G010082F03AtanMagnitude = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt5 : (1 : Int) * 424561878000000000 < (15793577865845628007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15369015987845628006 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (424561878000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 424561878000000000 * (15793577865845628007 : Int) = (424561878000000000 : Int) * 1 * (15793577865845628007 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082F03AtanMagnitude) = N3.frac (424561878000000000) (15793577865845628007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082F03AtanReduced = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hInt14 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (424561878000000000 : Int) * 15793577865845628007 = (424561878000000000 : Int) * 15793577865845628007 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082F03AtanMagnitude) = q11EdgeS002G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082F03AtanIndex_exact : atIdx q11EdgeS002G010082F03AtanReduced = q11EdgeS002G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G010082F03AtanReduced = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15793577865845628007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15793577865845628006 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (424561878000000000 : Int) * 8 < (1 : Int) * 15793577865845628007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12397082841845628006 rfl
  have hBridge13 : q11EdgeS002G010082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082F03AtanIndex]
theorem q11EdgeS002G010082F03AtanRatio_exact : (q11EdgeS002G010082F03AtanReduced - (q11EdgeS002G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082F03AtanReduced * ((q11EdgeS002G010082F03AtanIndex : Rat) / 4)) = q11EdgeS002G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G010082F03AtanReduced = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((424561878000000000 : Int) * 1 - (0 : Int) * 15793577865845628007) * (15793577865845628007 : Int) = (424561878000000000 : Int) * 15793577865845628007 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082F03AtanReduced - ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (424561878000000000) (15793577865845628007) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424561878000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15793577865845628007 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082F03AtanReduced * ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082F03AtanReduced * ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (424561878000000000 : Int) * 1 * (15793577865845628007 : Int) = (424561878000000000 : Int) * 15793577865845628007 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F03AtanReduced - ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F03AtanReduced * ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (424561878000000000) (15793577865845628007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082F03AtanRatio = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hInt35 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15793577865845628007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (424561878000000000 : Int) * 15793577865845628007 = (424561878000000000 : Int) * 15793577865845628007 := rfl
  have hBridge38 : ((q11EdgeS002G010082F03AtanReduced - ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F03AtanReduced * ((q11EdgeS002G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082F03AtanDown_exact : rdn q11EdgeS002G010082F03AtanRatio = q11EdgeS002G010082F03AtanDown := by
  have hBridge1 : q11EdgeS002G010082F03AtanRatio = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hInt2 : 0 < (15793577865845628007 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29556996238 : Int) * 15793577865845628007 ≤ (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6056227636353562334 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 < ((29556996238 : Int)+1) * 15793577865845628007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9737350229492065672 rfl
  have hBridge5 : (rdn q11EdgeS002G010082F03AtanRatio) = N3.frac (29556996238) 1099511627776 := root129_rdn_cert (29556996238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29556996238 : Int) * 549755813888 = (14778498119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082F03AtanRatio) = q11EdgeS002G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082F03AtanUp_exact : rup q11EdgeS002G010082F03AtanRatio = q11EdgeS002G010082F03AtanUp := by
  have hBridge1 : q11EdgeS002G010082F03AtanRatio = N3.frac (424561878000000000) (15793577865845628007) := rfl
  have hInt2 : 0 < (15793577865845628007 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29556996239 : Int)-1) * 15793577865845628007 < (424561878000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6056227636353562333 rfl
  have hInt4 : (424561878000000000 : Int) * 1099511627776 ≤ (29556996239 : Int) * 15793577865845628007 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9737350229492065673 rfl
  have hBridge5 : (rup q11EdgeS002G010082F03AtanRatio) = N3.frac (29556996239) 1099511627776 := root129_rup_cert (29556996239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F03AtanUp = N3.frac (29556996239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29556996239 : Int) * 1099511627776 = (29556996239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082F03AtanRatio) = q11EdgeS002G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082F03AtanH0 : Rat := ((113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881 : Rat) / (45 * 2 ^ 390))
def q11EdgeS002G010082F03AtanH1 : Rat := ((125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759 : Rat) / (45 * 2 ^ 312))
def q11EdgeS002G010082F03AtanH2 : Rat := ((248334691403087510107749026875513845790593297222323952266139189678905321 : Rat) / (45 * 2 ^ 234))
def q11EdgeS002G010082F03AtanH3 : Rat := ((821632884266504861002207572472310872842234386429 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G010082F03AtanH4 : Rat := ((302052760716395513781685 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F03AtanP1 : Rat := ((218404006653286538161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082F03AtanP2 : Rat := ((47700310122208830427251846874383709261921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082F03AtanP3 : Rat := ((10417938849294728602830408600788022481402651309620682510667281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082F03AtanP4 : Rat := ((2275319585754898207169689322358064807746326608510882478372960534967591958580610241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082F03AtanP5 : Rat := ((496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082F03AtanP6 : Rat := ((108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082F03AtanH6_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 6 0 = q11EdgeS002G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082F03AtanH5_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 5 1 = q11EdgeS002G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-218404006653286538161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH6)) = q11EdgeS002G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 5 0 q11EdgeS002G010082F03AtanH6 q11EdgeS002G010082F03AtanH5 q11EdgeS002G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4bbd6463c1fae5c : q11EdgeS002G010082F03AtanH4 = N3.frac (302052760716395513781685) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanH4_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 4 2 = q11EdgeS002G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH4 = N3.frac (302052760716395513781685) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4bbd6463c1fae5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-218404006653286538161 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-19854909695753321651 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH5) = N3.frac (-19854909695753321651) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-19854909695753321651 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302052760716395513781685 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH5)) = N3.frac (302052760716395513781685) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302052760716395513781685 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302052760716395513781685 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH5)) = q11EdgeS002G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 4 1 q11EdgeS002G010082F03AtanH5 q11EdgeS002G010082F03AtanH4 q11EdgeS002G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c406c02308ffca3 : q11EdgeS002G010082F03AtanH3 = N3.frac (821632884266504861002207572472310872842234386429) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanH3_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 3 3 = q11EdgeS002G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH3 = N3.frac (821632884266504861002207572472310872842234386429) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c406c02308ffca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH4 = N3.frac (302052760716395513781685) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4bbd6463c1fae5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-218404006653286538161 : Int) * (302052760716395513781685 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-65969533161147212480735132942617959175381285 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH4) = N3.frac (-65969533161147212480735132942617959175381285) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-65969533161147212480735132942617959175381285 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821632884266504861002207572472310872842234386429 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH4)) = N3.frac (821632884266504861002207572472310872842234386429) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821632884266504861002207572472310872842234386429 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821632884266504861002207572472310872842234386429 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH4)) = q11EdgeS002G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 3 2 q11EdgeS002G010082F03AtanH4 q11EdgeS002G010082F03AtanH3 q11EdgeS002G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4d73951f7d557e74 : q11EdgeS002G010082F03AtanH2 = N3.frac (248334691403087510107749026875513845790593297222323952266139189678905321) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanH2_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 2 4 = q11EdgeS002G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH2 = N3.frac (248334691403087510107749026875513845790593297222323952266139189678905321) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d73951f7d557e74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH3 = N3.frac (821632884266504861002207572472310872842234386429) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4c406c02308ffca3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-218404006653286538161 : Int) * (821632884266504861002207572472310872842234386429 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-25635416274557247980436833291814099529325155161992743942336475573867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH3) = N3.frac (-25635416274557247980436833291814099529325155161992743942336475573867) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-25635416274557247980436833291814099529325155161992743942336475573867 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (248334691403087510107749026875513845790593297222323952266139189678905321 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH3)) = N3.frac (248334691403087510107749026875513845790593297222323952266139189678905321) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (248334691403087510107749026875513845790593297222323952266139189678905321 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (248334691403087510107749026875513845790593297222323952266139189678905321 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH3)) = q11EdgeS002G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 2 3 q11EdgeS002G010082F03AtanH3 q11EdgeS002G010082F03AtanH2 q11EdgeS002G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6795ed72c451dde4 : q11EdgeS002G010082F03AtanH1 = N3.frac (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanH1_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 1 5 = q11EdgeS002G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH1 = N3.frac (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6795ed72c451dde4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH2 = N3.frac (248334691403087510107749026875513845790593297222323952266139189678905321) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d73951f7d557e74
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-218404006653286538161 : Int) * (248334691403087510107749026875513845790593297222323952266139189678905321 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-54237291593441783828101166417442345096852803844664521085340129122684257967421724324172454681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH2) = N3.frac (-54237291593441783828101166417442345096852803844664521085340129122684257967421724324172454681) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-54237291593441783828101166417442345096852803844664521085340129122684257967421724324172454681 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH2)) = N3.frac (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH2)) = q11EdgeS002G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 1 4 q11EdgeS002G010082F03AtanH2 q11EdgeS002G010082F03AtanH1 q11EdgeS002G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94ab3e39f6946608 : q11EdgeS002G010082F03AtanH0 = N3.frac (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanH0_exact : hsum (-q11EdgeS002G010082F03AtanDown ^ 2) 0 6 = q11EdgeS002G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge8 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (-218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F03AtanH0 = N3.frac (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94ab3e39f6946608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F03AtanH1 = N3.frac (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6795ed72c451dde4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-218404006653286538161 : Int) * (125101253094397383356505201929454751869905365302990458717999129079210502799491985503583762326759 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-27322614913163249234620417778659929072005075210448237501259355732105698305453681327748939367816678946094197604950199 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH1) = N3.frac (-27322614913163249234620417778659929072005075210448237501259355732105698305453681327748939367816678946094197604950199) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-27322614913163249234620417778659929072005075210448237501259355732105698305453681327748939367816678946094197604950199 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH1)) = N3.frac (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F03AtanDown ^ 2)) * q11EdgeS002G010082F03AtanH1)) = q11EdgeS002G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F03AtanDown ^ 2) 0 5 q11EdgeS002G010082F03AtanH1 q11EdgeS002G010082F03AtanH0 q11EdgeS002G010082F03AtanH1_exact hBridge33
theorem q11EdgeS002G010082F03AtanP0_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d64311bd5867dda8 : q11EdgeS002G010082F03AtanP1 = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP1_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP1 = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d64311bd5867dda8
  have hBridge2 : q11EdgeS002G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP0 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218404006653286538161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (218404006653286538161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP0 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 0 q11EdgeS002G010082F03AtanP0 q11EdgeS002G010082F03AtanP1 q11EdgeS002G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_068b7922d3a87019 : q11EdgeS002G010082F03AtanP2 = N3.frac (47700310122208830427251846874383709261921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP2_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP2 = N3.frac (47700310122208830427251846874383709261921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_068b7922d3a87019
  have hBridge2 : q11EdgeS002G010082F03AtanP1 = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d64311bd5867dda8
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218404006653286538161 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (47700310122208830427251846874383709261921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP1 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (47700310122208830427251846874383709261921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47700310122208830427251846874383709261921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (47700310122208830427251846874383709261921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP1 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 1 q11EdgeS002G010082F03AtanP1 q11EdgeS002G010082F03AtanP2 q11EdgeS002G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb97d8f5aebbb755 : q11EdgeS002G010082F03AtanP3 = N3.frac (10417938849294728602830408600788022481402651309620682510667281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP3_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP3 = N3.frac (10417938849294728602830408600788022481402651309620682510667281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb97d8f5aebbb755
  have hBridge2 : q11EdgeS002G010082F03AtanP2 = N3.frac (47700310122208830427251846874383709261921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_068b7922d3a87019
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47700310122208830427251846874383709261921 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10417938849294728602830408600788022481402651309620682510667281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP2 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (10417938849294728602830408600788022481402651309620682510667281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10417938849294728602830408600788022481402651309620682510667281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10417938849294728602830408600788022481402651309620682510667281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP2 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 2 q11EdgeS002G010082F03AtanP2 q11EdgeS002G010082F03AtanP3 q11EdgeS002G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a861292108fcd7bc : q11EdgeS002G010082F03AtanP4 = N3.frac (2275319585754898207169689322358064807746326608510882478372960534967591958580610241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP4_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP4 = N3.frac (2275319585754898207169689322358064807746326608510882478372960534967591958580610241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a861292108fcd7bc
  have hBridge2 : q11EdgeS002G010082F03AtanP3 = N3.frac (10417938849294728602830408600788022481402651309620682510667281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eb97d8f5aebbb755
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10417938849294728602830408600788022481402651309620682510667281 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2275319585754898207169689322358064807746326608510882478372960534967591958580610241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP3 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (2275319585754898207169689322358064807746326608510882478372960534967591958580610241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2275319585754898207169689322358064807746326608510882478372960534967591958580610241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2275319585754898207169689322358064807746326608510882478372960534967591958580610241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP3 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 3 q11EdgeS002G010082F03AtanP3 q11EdgeS002G010082F03AtanP4 q11EdgeS002G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_190e98088b7be964 : q11EdgeS002G010082F03AtanP5 = N3.frac (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP5_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP5 = N3.frac (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_190e98088b7be964
  have hBridge2 : q11EdgeS002G010082F03AtanP4 = N3.frac (2275319585754898207169689322358064807746326608510882478372960534967591958580610241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a861292108fcd7bc
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2275319585754898207169689322358064807746326608510882478372960534967591958580610241 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP4 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP4 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 4 q11EdgeS002G010082F03AtanP4 q11EdgeS002G010082F03AtanP5 q11EdgeS002G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b2989a30270c5de : q11EdgeS002G010082F03AtanP6 = N3.frac (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanP6_exact : (q11EdgeS002G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G010082F03AtanP6 = N3.frac (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b2989a30270c5de
  have hBridge2 : q11EdgeS002G010082F03AtanP5 = N3.frac (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_190e98088b7be964
  have hBridge3 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14778498119 : Int) * (14778498119 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (218404006653286538161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F03AtanDown ^ 2) = (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanDown) := pow_two q11EdgeS002G010082F03AtanDown
  have hBridge10 : (q11EdgeS002G010082F03AtanDown ^ 2) = N3.frac (218404006653286538161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (496938913945565957955816089389258447712603698615052154210377276508208503645044089506574009601713906801 : Int) * (218404006653286538161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F03AtanP5 * (q11EdgeS002G010082F03AtanDown ^ 2)) = N3.frac (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F03AtanP5 * (q11EdgeS002G010082F03AtanDown ^ 2)) = q11EdgeS002G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F03AtanDown ^ 2) 5 q11EdgeS002G010082F03AtanP5 q11EdgeS002G010082F03AtanP6 q11EdgeS002G010082F03AtanP5_exact hBridge19
def q11EdgeS002G010082F03AtanSeries : QI := ⟨((6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Rat) / (585 * 2 ^ 507)), ((6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS002G010082F03AtanShifted : QI := ⟨((6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Rat) / (585 * 2 ^ 507)), ((6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS002G010082F03AtanPositive : QI := ⟨((7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Rat) / (11157989501953125 * 2 ^ 507)), ((7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Rat) / (11157989501953125 * 2 ^ 507))⟩
def q11EdgeS002G010082F03AtanValue : QI := ⟨((848779473263 : Rat) / 549755813888), ((53048717079 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_ae6f3f2f225f1544 : q11EdgeS002G010082F03AtanSeries.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_595902ec8e388053 : q11EdgeS002G010082F03AtanSeries.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanSeries_exact : atser q11EdgeS002G010082F03AtanRatio = q11EdgeS002G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082F03AtanRatio q11EdgeS002G010082F03AtanDown q11EdgeS002G010082F03AtanUp q11EdgeS002G010082F03AtanH0 q11EdgeS002G010082F03AtanP6 q11EdgeS002G010082F03AtanSeries
    q11EdgeS002G010082F03AtanDown_exact q11EdgeS002G010082F03AtanUp_exact q11EdgeS002G010082F03AtanH0_exact q11EdgeS002G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03AtanDown = N3.frac (14778498119) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082F03AtanUp = N3.frac (29556996239) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082F03AtanH0 = N3.frac (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_94ab3e39f6946608
  have hBridge7 : q11EdgeS002G010082F03AtanP6 = N3.frac (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b2989a30270c5de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14778498119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14778498119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (14778498119 : Int) * (113450455230702936882129015070634947829557644023730038166189825648495573003606512879545337874700740366576994414478679881 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (1676627339226637063760319373936701228634780774806765960402834547743229780813626030806510049356484349195365482423046676986961643839 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) = N3.frac (1676627339226637063760319373936701228634780774806765960402834547743229780813626030806510049356484349195365482423046676986961643839) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14778498119 : Int) * (108533449867644373923763675190712907582467760553035541694428175951325320551130234641111130210460743095289897392355883932961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) = N3.frac (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat)) = N3.frac (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((1676627339226637063760319373936701228634780774806765960402834547743229780813626030806510049356484349195365482423046676986961643839 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) - ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat))) = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((1676627339226637063760319373936701228634780774806765960402834547743229780813626030806510049356484349195365482423046676986961643839 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1603961384717563178993274123206477670976520636711178152671252871077262285321950215967689477885258165957083986372634435681846460600359 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (6587483760854285629415035155443895429987912356379184079712839927617808085037372385116644735781924874872389003782104159254383832391064007607705091280377563 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) + ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat))) = N3.frac (6587483760854285629415035155443895429987912356379184079712839927617808085037372385116644735781924874872389003782104159254383832391064007607705091280377563) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29556996239 : Int) * 549755813888 - (14778498119 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G010082F03AtanUp - q11EdgeS002G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((6587483760854285629415035155443895429987912356379184079712839927617808085037372385116644735781924874872389003782104159254383832391064007607705091280377563 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) + ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F03AtanUp - q11EdgeS002G010082F03AtanDown)) = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082F03AtanSeries.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae6f3f2f225f1544
  have hBridge52 : q11EdgeS002G010082F03AtanSeries.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_595902ec8e388053
  have hInt53 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) - ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat))) = q11EdgeS002G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanH0) + ((q11EdgeS002G010082F03AtanDown * q11EdgeS002G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F03AtanUp - q11EdgeS002G010082F03AtanDown)) = q11EdgeS002G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bcec618e2e05a826 : q11EdgeS002G010082F03AtanShifted.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb315616bd423370 : q11EdgeS002G010082F03AtanShifted.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanShifted_exact : atanS q11EdgeS002G010082F03AtanReduced = q11EdgeS002G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082F03AtanReduced q11EdgeS002G010082F03AtanRatio q11EdgeS002G010082F03AtanIndex q11EdgeS002G010082F03AtanSeries q11EdgeS002G010082F03AtanShifted
    q11EdgeS002G010082F03AtanIndex_exact q11EdgeS002G010082F03AtanRatio_exact q11EdgeS002G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03AtanSeries.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae6f3f2f225f1544
  have hBridge5 : q11EdgeS002G010082F03AtanSeries.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_595902ec8e388053
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * 1) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * 1 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082F03AtanSeries.lo) = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * 1) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * 1 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082F03AtanSeries.hi) = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082F03AtanShifted.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcec618e2e05a826
  have hBridge17 : q11EdgeS002G010082F03AtanShifted.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb315616bd423370
  have hInt18 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082F03AtanSeries.lo) = q11EdgeS002G010082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082F03AtanSeries.hi) = q11EdgeS002G010082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b8e32a866afe270f : q11EdgeS002G010082F03AtanPositive.lo = N3.frac (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5d99c00a6e3306d : q11EdgeS002G010082F03AtanPositive.hi = N3.frac (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F03AtanPositive_exact : atanP q11EdgeS002G010082F03AtanMagnitude = q11EdgeS002G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082F03AtanMagnitude q11EdgeS002G010082F03AtanReduced q11EdgeS002G010082F03AtanShifted q11EdgeS002G010082F03AtanPositive
    q11EdgeS002G010082F03AtanReduced_exact q11EdgeS002G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03AtanMagnitude = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (1 : Int) * 424561878000000000 < (15793577865845628007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15369015987845628006 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082F03AtanShifted.lo = N3.frac (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcec618e2e05a826
  have hBridge24 : q11EdgeS002G010082F03AtanShifted.hi = N3.frac (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb315616bd423370
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 507 : Nat) : Int) - (6587483761077213229748879815521804900133054237343897203914379005163292316162963506602187080480457476226410342054625979897208890300467946300623016927860443 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Int) * 100000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F03AtanShifted.hi) = N3.frac (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 507 : Nat) : Int) - (6587483760854285629270678630819314743878517685290601089324953070313802051296959626719691130102949355435296950772430924318246273617526908396338909826345253 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Int) * 200000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F03AtanShifted.lo) = N3.frac (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082F03AtanPositive.lo = N3.frac (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e32a866afe270f
  have hBridge46 : q11EdgeS002G010082F03AtanPositive.hi = N3.frac (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5d99c00a6e3306d
  have hInt47 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F03AtanShifted.hi) = q11EdgeS002G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F03AtanShifted.lo) = q11EdgeS002G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082F03AtanValue_exact : atanI q11EdgeS002G010082F03AtanArgument = q11EdgeS002G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082F03AtanArgument q11EdgeS002G010082F03AtanMagnitude q11EdgeS002G010082F03AtanPositive q11EdgeS002G010082F03AtanValue
    q11EdgeS002G010082F03AtanMagnitude_exact q11EdgeS002G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03AtanArgument = N3.frac (15793577865845628007) (424561878000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (424561878000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424561877999999999 rfl
  have hInt7 : (0 : Int) * 424561878000000000 ≤ (15793577865845628007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15793577865845628007 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F03AtanPositive.lo = N3.frac (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e32a866afe270f
  have hBridge10 : q11EdgeS002G010082F03AtanPositive.hi = N3.frac (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5d99c00a6e3306d
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1697558946526 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) ≤ (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1667265160737021752155513111777791117702637164332934359233554025021881560219263441902526541314667027280259555024386669097266558964725061222569170078135918729886536040448 rfl
  have hInt13 : (7218031737792396706834950657107001725124861686398737996434534789925953369391272885540713819989008862441796820736933562140776475989433647813659483631971749241980192817873 : Int) * 1099511627776 < ((1697558946526 : Int)+1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3007865468216208213561566899560454741786463414122126436293119437713075155837217550789643878633218548728697257023031889350956329412577074852130997499464081270113463959551 rfl
  have hBridge14 : (rdn q11EdgeS002G010082F03AtanPositive.lo) = N3.frac (1697558946526) 1099511627776 := root129_rdn_cert (1697558946526 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1697558946528 : Int)-1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) < (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1667265189466199934979402235026920242091013324369077108658198094502493722386817601112099485846895053450167848787291595517379638308859885980375954323613080651821310017535 rfl
  have hInt17 : (7218031737796648713398208992760283998844410384338525846569943891734272722915453262892430594810317346979673135164290540977146078025343291530283458393024733120290705374511 : Int) * 1099511627776 ≤ (1697558946528 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3007865439487030030737677776311325617398087254085983686868475368232462993669663391580070934100990522558788963260126962930843250068442250094324213253986919348178689982464 rfl
  have hBridge18 : (rup q11EdgeS002G010082F03AtanPositive.hi) = N3.frac (1697558946528) 1099511627776 := root129_rup_cert (1697558946528 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082F03AtanValue.lo = N3.frac (848779473263) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G010082F03AtanValue.hi = N3.frac (53048717079) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697558946526 : Int) * 549755813888 = (848779473263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082F03AtanPositive.lo) = q11EdgeS002G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697558946528 : Int) * 34359738368 = (53048717079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082F03AtanPositive.hi) = q11EdgeS002G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082F03 : EV := ⟨⟨((5287010394057 : Rat) / 1099511627776), ((330438149629 : Rat) / 68719476736)⟩, ⟨((3901756300725 : Rat) / 2199023255552), ((3901756300727 : Rat) / 2199023255552)⟩, ⟨((848779473263 : Rat) / 549755813888), ((53048717079 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G010082F03AtU_exact : edge q11EdgeS002G010082F03U q11EdgeS002G010082Y = q11EdgeS002G010082F03 := by
  refine q11Edge082_exact q11EdgeS002G010082F03U q11EdgeS002G010082Y q11EdgeS002G010082F03LogArgument q11EdgeS002G010082F03AtanArgument q11EdgeS002G010082F03LogValue q11EdgeS002G010082F03AtanValue q11EdgeS002G010082F03
    q11EdgeS002G010082F03LogArgument_exact q11EdgeS002G010082F03AtanArgument_exact q11EdgeS002G010082F03LogValue_exact q11EdgeS002G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F03U = N3.frac (47380733597536884021) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (47380733597536884021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47380733597536884021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082F03LogValue.lo = N3.frac (3901756300725) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082F03LogValue.hi = N3.frac (3901756300727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901756300725 : Int) * (2199023255552 : Int) = (3901756300725 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) = N3.frac (3901756300725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901756300727 : Int) * (2199023255552 : Int) = (3901756300727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) = N3.frac (3901756300727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082F03AtanValue.lo = N3.frac (848779473263) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G010082F03AtanValue.hi = N3.frac (53048717079) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901756300725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702733045173 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702733045173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47380733597536884021 : Int) * (1702733045173 : Int) * (17677220193726084550796247040000 : Int) = (80676740801064649941263054880633 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (80676740801064649941263054880633) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (848779473263 : Int) * (6905164138174251777654784 : Int) = (1689184721139328443346875 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.lo) = N3.frac (1689184721139328443346875) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((80676740801064649941263054880633 : Int) * 6905164138174251777654784 + (1689184721139328443346875 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (85001053687181330756231054880633 : Int) * 17677220193726084550796247040000 * 6905164138174251777654784 := rfl
  have hBridge57 : ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.lo)) = N3.frac (85001053687181330756231054880633) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901756300727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702733045175 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702733045175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (707088807749043382031849881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47380733597536884021 : Int) * (1702733045175 : Int) * (707088807749043382031849881600 : Int) = (3227069632046376456338325145947 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (3227069632046376456338325145947) (707088807749043382031849881600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (431572758635890736103424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (53048717079 : Int) * (431572758635890736103424 : Int) = (105574045071332411071875 : Int) * 1607733810826729 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.hi) = N3.frac (105574045071332411071875) (431572758635890736103424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (707088807749043382031849881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (431572758635890736103424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (707088807749043382031849881600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3227069632046376456338325145947 : Int) * 431572758635890736103424 + (105574045071332411071875 : Int) * 707088807749043382031849881600) * (707088807749043382031849881600 : Int) = (3400042147491247478638485145947 : Int) * 707088807749043382031849881600 * 431572758635890736103424 := rfl
  have hBridge77 : ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.hi)) = N3.frac (3400042147491247478638485145947) (707088807749043382031849881600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5287010394057 : Int) * 17677220193726084550796247040000 ≤ (85001053687181330756231054880633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807525036494310499259365982208 rfl
  have hInt80 : (85001053687181330756231054880633 : Int) * 1099511627776 < ((5287010394057 : Int)+1) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13869695157231774051536881057791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.lo))) = N3.frac (5287010394057) 1099511627776 := root129_rdn_cert (5287010394057 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (707088807749043382031849881600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5287010394064 : Int)-1) * 707088807749043382031849881600 < (3400042147491247478638485145947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301490703163694924107006083071 rfl
  have hInt84 : (3400042147491247478638485145947 : Int) * 1099511627776 ≤ (5287010394064 : Int) * 707088807749043382031849881600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405598104585348457924843798528 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.hi))) = N3.frac (5287010394064) 1099511627776 := root129_rup_cert (5287010394064 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082F03.g.lo = N3.frac (5287010394057) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5287010394057 : Int) * 1099511627776 = (5287010394057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.lo))) = q11EdgeS002G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082F03.g.hi = N3.frac (330438149629) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5287010394064 : Int) * 68719476736 = (330438149629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F03AtanValue.hi))) = q11EdgeS002G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082F03.l.lo = N3.frac (3901756300725) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901756300725 : Int) * 2199023255552 = (3901756300725 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.lo) = q11EdgeS002G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082F03.l.hi = N3.frac (3901756300727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901756300727 : Int) * 2199023255552 = (3901756300727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F03LogValue.hi) = q11EdgeS002G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082F03.a.lo = N3.frac (848779473263) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848779473263 : Int) * 549755813888 = (848779473263 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G010082F03AtanValue.lo = q11EdgeS002G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082F03.a.hi = N3.frac (53048717079) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (53048717079 : Int) * 34359738368 = (53048717079 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G010082F03AtanValue.hi = q11EdgeS002G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082F03_exact : edge (q11EdgeS002G010082X + frequencyEdge 3) q11EdgeS002G010082Y = q11EdgeS002G010082F03 := by
  rw [q11EdgeS002G010082F03U_exact]
  exact q11EdgeS002G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
