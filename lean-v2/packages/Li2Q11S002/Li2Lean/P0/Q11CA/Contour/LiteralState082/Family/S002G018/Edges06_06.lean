/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082P06U : Rat := ((109360162202430831321 : Rat) / 78572607196634645000)
def q11EdgeS002G018082P06LogArgument : Rat := ((12143027647244460886698271973311154605041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082P06AtanArgument : Rat := ((36453387400810277107 : Rat) / 4513960693750000000)
theorem q11EdgeS002G018082P06U_exact : q11EdgeS002G018082X - pinnedEdge 6 = q11EdgeS002G018082P06U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (32 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (109360162202430831321 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 6) = N3.frac (109360162202430831321) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P06U = N3.frac (109360162202430831321) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109360162202430831321 : Int) * 78572607196634645000 = (109360162202430831321 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 6) = q11EdgeS002G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P06LogArgument_exact : q11EdgeS002G018082P06U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P06LogArgument := by
  have hBridge1 : q11EdgeS002G018082P06U = N3.frac (109360162202430831321) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109360162202430831321 : Int) * (109360162202430831321 : Int) * (6173654601676642407004213614276025000000 : Int) = (11959645076941981055096709473311154605041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082P06U * q11EdgeS002G018082P06U) = N3.frac (11959645076941981055096709473311154605041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06U ^ 2) = (q11EdgeS002G018082P06U * q11EdgeS002G018082P06U) := pow_two q11EdgeS002G018082P06U
  have hBridge8 : (q11EdgeS002G018082P06U ^ 2) = N3.frac (11959645076941981055096709473311154605041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11959645076941981055096709473311154605041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P06U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P06LogArgument = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 = (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P06U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P06AtanArgument_exact : q11EdgeS002G018082P06U / q11EdgeS002G018082Y = q11EdgeS002G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P06U = N3.frac (109360162202430831321) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109360162202430831321 : Int) * 15714521439326929 * (4513960693750000000 : Int) = (36453387400810277107 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P06U / q11EdgeS002G018082Y) = N3.frac (36453387400810277107) (4513960693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P06AtanArgument = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hInt10 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36453387400810277107 : Int) * 4513960693750000000 = (36453387400810277107 : Int) * 4513960693750000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P06U / q11EdgeS002G018082Y) = q11EdgeS002G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P06LogK : Int := 1
def q11EdgeS002G018082P06LogDown : Rat := ((540660312083 : Rat) / 549755813888)
def q11EdgeS002G018082P06LogUp : Rat := ((1081320624167 : Rat) / 1099511627776)
def q11EdgeS002G018082P06LogY : Rat := ((-9095501805 : Rat) / 1090416125971)
theorem q11EdgeS002G018082P06LogK_exact : logRed q11EdgeS002G018082P06LogArgument = q11EdgeS002G018082P06LogK := by
  have hBridge1 : q11EdgeS002G018082P06LogArgument = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1745368657580000007382404961210570892561 : Int) * 12143027647244460886698271973311154605041 + (-3432984387865172011125141033233458643072 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P06LogArgument.num = (12143027647244460886698271973311154605041 : Int) ∧ q11EdgeS002G018082P06LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (1745368657580000007382404961210570892561) (-3432984387865172011125141033233458643072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12143027647244460886698271973311154605041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12143027647244460886698271973311154605041 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12143027647244460886698271973311154605041 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12143027647244460886698271973311154605041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P06LogArgument / pow2z (1 : Int)) = N3.frac (12143027647244460886698271973311154605041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12347309203353284814008427228552050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12347309203353284814008427228552049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12143027647244460886698271973311154605041 : Int) * 3 ≤ (4 : Int) * 12347309203353284814008427228552050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12960153871679756595938892994274736184877 rfl
  have hBridge42 : (q11EdgeS002G018082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12347309203353284814008427228552050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12347309203353284814008427228552049999999 rfl
  have hInt45 : (2 : Int) * 12347309203353284814008427228552050000000 ≤ (12143027647244460886698271973311154605041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11734464535026813032077961462829363815123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12143027647244460886698271973311154605041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G018082P06LogDown_exact : rdn (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK) = q11EdgeS002G018082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogArgument = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12143027647244460886698271973311154605041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK) = N3.frac (12143027647244460886698271973311154605041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12347309203353284814008427228552050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081320624166 : Int) * 12347309203353284814008427228552050000000 ≤ (12143027647244460886698271973311154605041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10158555243219572379814985907787985218816 rfl
  have hInt18 : (12143027647244460886698271973311154605041 : Int) * 1099511627776 < ((1081320624166 : Int)+1) * 12347309203353284814008427228552050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2188753960133712434193441320764064781183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK)) = N3.frac (1081320624166) 1099511627776 := root129_rdn_cert (1081320624166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P06LogDown = N3.frac (540660312083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081320624166 : Int) * 549755813888 = (540660312083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK)) = q11EdgeS002G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P06LogUp_exact : rup (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK) = q11EdgeS002G018082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogArgument = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12143027647244460886698271973311154605041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (12143027647244460886698271973311154605041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK) = N3.frac (12143027647244460886698271973311154605041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12347309203353284814008427228552050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081320624167 : Int)-1) * 12347309203353284814008427228552050000000 < (12143027647244460886698271973311154605041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10158555243219572379814985907787985218815 rfl
  have hInt18 : (12143027647244460886698271973311154605041 : Int) * 1099511627776 ≤ (1081320624167 : Int) * 12347309203353284814008427228552050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2188753960133712434193441320764064781184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK)) = N3.frac (1081320624167) 1099511627776 := root129_rup_cert (1081320624167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P06LogUp = N3.frac (1081320624167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081320624167 : Int) * 1099511627776 = (1081320624167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P06LogArgument / pow2z q11EdgeS002G018082P06LogK)) = q11EdgeS002G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P06LogY_exact : logCoordinate q11EdgeS002G018082P06LogDown = q11EdgeS002G018082P06LogY := by
  have hBridge1 : q11EdgeS002G018082P06LogDown = N3.frac (540660312083) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540660312083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-9095501805 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P06LogDown - (1 : Rat)) = N3.frac (-9095501805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540660312083 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1090416125971 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P06LogDown + (1 : Rat)) = N3.frac (1090416125971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9095501805 : Int) * 549755813888 * (1090416125971 : Int) = (-9095501805 : Int) * 549755813888 * (1090416125971 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P06LogDown - (1 : Rat)) / (q11EdgeS002G018082P06LogDown + (1 : Rat))) = N3.frac (-9095501805) (1090416125971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P06LogDown = ((q11EdgeS002G018082P06LogDown - (1 : Rat)) / (q11EdgeS002G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P06LogDown = N3.frac (-9095501805) (1090416125971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt23 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9095501805 : Int) * 1090416125971 = (-9095501805 : Int) * 1090416125971 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P06LogDown = q11EdgeS002G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P06LogH0 : Rat := ((182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452 : Rat) / 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477)
def q11EdgeS002G018082P06LogH1 : Rat := ((153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477 : Rat) / 461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991)
def q11EdgeS002G018082P06LogH2 : Rat := ((129439224683203025275755450804490633994679189619925334921144525292321546592 : Rat) / 647163958783950452862806872679022217232114599838500390316194565886839038585)
def q11EdgeS002G018082P06LogH3 : Rat := ((15551964290424605958407640849982984751992980026791 : Rat) / 108857858764180527538264388309226509172064566148637)
def q11EdgeS002G018082P06LogH4 : Rat := ((13079825158931403971943476 : Rat) / 117711725449982770328591259)
def q11EdgeS002G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P06LogP1 : Rat := ((82728153084758258025 : Rat) / 1189007327777603740692841)
def q11EdgeS002G018082P06LogP2 : Rat := ((6843947312815197282995317953432476900625 : Rat) / 1413738425508838019977459588431513106130708651281)
def q11EdgeS002G018082P06LogP3 : Rat := ((566187120998595553801916842388604928167815607183026033765625 : Rat) / 1680945347490780397046251617348109655148349609970130883938167703602179321)
def q11EdgeS002G018082P06LogP4 : Rat := ((46839614820590359852075565842162031420787693048259582458586755110824206125390625 : Rat) / 1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961)
def q11EdgeS002G018082P06LogP5 : Rat := ((3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625 : Rat) / 2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201)
def q11EdgeS002G018082P06LogP6 : Rat := ((320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625 : Rat) / 2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041)
theorem q11EdgeS002G018082P06LogH6_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 6 0 = q11EdgeS002G018082P06LogH6 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P06LogH5_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 5 1 = q11EdgeS002G018082P06LogH5 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1189007327777603740692841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH6)) = q11EdgeS002G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 5 0 q11EdgeS002G018082P06LogH6 q11EdgeS002G018082P06LogH5 q11EdgeS002G018082P06LogH6_exact hBridge32
theorem q11EdgeS002G018082P06LogH4_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 4 2 = q11EdgeS002G018082P06LogH4 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH4 = N3.frac (13079825158931403971943476) (117711725449982770328591259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13079080605553641147621251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (1 : Int) * (13079080605553641147621251 : Int) = (82728153084758258025 : Int) * 1189007327777603740692841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH5) = N3.frac (82728153084758258025) (13079080605553641147621251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13079080605553641147621251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117711725449982770328591259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13079080605553641147621251 + (82728153084758258025 : Int) * 9) * (117711725449982770328591259 : Int) = (13079825158931403971943476 : Int) * 9 * 13079080605553641147621251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH5)) = N3.frac (13079825158931403971943476) (117711725449982770328591259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117711725449982770328591259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117711725449982770328591259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13079825158931403971943476 : Int) * 117711725449982770328591259 = (13079825158931403971943476 : Int) * 117711725449982770328591259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH5)) = q11EdgeS002G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 4 1 q11EdgeS002G018082P06LogH5 q11EdgeS002G018082P06LogH4 q11EdgeS002G018082P06LogH5_exact hBridge32
theorem q11EdgeS002G018082P06LogH3_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 3 3 = q11EdgeS002G018082P06LogH3 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH3 = N3.frac (15551964290424605958407640849982984751992980026791) (108857858764180527538264388309226509172064566148637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH4 = N3.frac (13079825158931403971943476) (117711725449982770328591259) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117711725449982770328591259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15551122680597218219752055472746644167437795164091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (13079825158931403971943476 : Int) * (15551122680597218219752055472746644167437795164091 : Int) = (120229975341105522226482462334369222169266100 : Int) * 1189007327777603740692841 * 117711725449982770328591259 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH4) = N3.frac (120229975341105522226482462334369222169266100) (15551122680597218219752055472746644167437795164091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15551122680597218219752055472746644167437795164091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108857858764180527538264388309226509172064566148637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15551122680597218219752055472746644167437795164091 + (120229975341105522226482462334369222169266100 : Int) * 7) * (108857858764180527538264388309226509172064566148637 : Int) = (15551964290424605958407640849982984751992980026791 : Int) * 7 * 15551122680597218219752055472746644167437795164091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH4)) = N3.frac (15551964290424605958407640849982984751992980026791) (108857858764180527538264388309226509172064566148637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108857858764180527538264388309226509172064566148637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108857858764180527538264388309226509172064566148637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15551964290424605958407640849982984751992980026791 : Int) * 108857858764180527538264388309226509172064566148637 = (15551964290424605958407640849982984751992980026791 : Int) * 108857858764180527538264388309226509172064566148637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH4)) = q11EdgeS002G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 3 2 q11EdgeS002G018082P06LogH4 q11EdgeS002G018082P06LogH3 q11EdgeS002G018082P06LogH4_exact hBridge32
theorem q11EdgeS002G018082P06LogH2_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 2 4 = q11EdgeS002G018082P06LogH2 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH2 = N3.frac (129439224683203025275755450804490633994679189619925334921144525292321546592) (647163958783950452862806872679022217232114599838500390316194565886839038585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH3 = N3.frac (15551964290424605958407640849982984751992980026791) (108857858764180527538264388309226509172064566148637) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108857858764180527538264388309226509172064566148637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129432791756790090572561374535804443446422919967700078063238913177367807717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (15551964290424605958407640849982984751992980026791 : Int) * (129432791756790090572561374535804443446422919967700078063238913177367807717 : Int) = (1286585282586940638815253737238109651253930445051371581122422990747775 : Int) * 1189007327777603740692841 * 108857858764180527538264388309226509172064566148637 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH3) = N3.frac (1286585282586940638815253737238109651253930445051371581122422990747775) (129432791756790090572561374535804443446422919967700078063238913177367807717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129432791756790090572561374535804443446422919967700078063238913177367807717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647163958783950452862806872679022217232114599838500390316194565886839038585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129432791756790090572561374535804443446422919967700078063238913177367807717 + (1286585282586940638815253737238109651253930445051371581122422990747775 : Int) * 5) * (647163958783950452862806872679022217232114599838500390316194565886839038585 : Int) = (129439224683203025275755450804490633994679189619925334921144525292321546592 : Int) * 5 * 129432791756790090572561374535804443446422919967700078063238913177367807717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH3)) = N3.frac (129439224683203025275755450804490633994679189619925334921144525292321546592) (647163958783950452862806872679022217232114599838500390316194565886839038585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647163958783950452862806872679022217232114599838500390316194565886839038585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647163958783950452862806872679022217232114599838500390316194565886839038585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129439224683203025275755450804490633994679189619925334921144525292321546592 : Int) * 647163958783950452862806872679022217232114599838500390316194565886839038585 = (129439224683203025275755450804490633994679189619925334921144525292321546592 : Int) * 647163958783950452862806872679022217232114599838500390316194565886839038585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH3)) = q11EdgeS002G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 2 3 q11EdgeS002G018082P06LogH3 q11EdgeS002G018082P06LogH2 q11EdgeS002G018082P06LogH3_exact hBridge32
theorem q11EdgeS002G018082P06LogH1_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 1 5 = q11EdgeS002G018082P06LogH1 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH1 = N3.frac (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477) (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH2 = N3.frac (129439224683203025275755450804490633994679189619925334921144525292321546592) (647163958783950452862806872679022217232114599838500390316194565886839038585) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647163958783950452862806872679022217232114599838500390316194565886839038585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (129439224683203025275755450804490633994679189619925334921144525292321546592 : Int) * (153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997 : Int) = (2141653598952887921866087004904190306453206433922010037367244088395291466940466554662359080160 : Int) * 1189007327777603740692841 * 647163958783950452862806872679022217232114599838500390316194565886839038585 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH2) = N3.frac (2141653598952887921866087004904190306453206433922010037367244088395291466940466554662359080160) (153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997 + (2141653598952887921866087004904190306453206433922010037367244088395291466940466554662359080160 : Int) * 3) * (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 : Int) = (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477 : Int) * 3 * 153896537853536042730166589177991376457920278209648234746130399313014999135109144940060750846453997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH2)) = N3.frac (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477) (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477 : Int) * 461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 = (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477 : Int) * 461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH2)) = q11EdgeS002G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 1 4 q11EdgeS002G018082P06LogH2 q11EdgeS002G018082P06LogH1 q11EdgeS002G018082P06LogH2_exact hBridge32
theorem q11EdgeS002G018082P06LogH0_exact : hsum (q11EdgeS002G018082P06LogY ^ 2) 0 6 = q11EdgeS002G018082P06LogH0 := by
  have hBridge1 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt2 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge6 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge8 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P06LogH0 = N3.frac (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452) (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P06LogH1 = N3.frac (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477) (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991) := rfl
  have hInt19 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82728153084758258025 : Int) * (153902962814332901393932187439006089028839637828950000776242501045280185009509966339724737923694477 : Int) * (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) = (4244035955967329964160114499557520137805803004743491727673601124064437088967412359944460300889251054307660080944475975 : Int) * 1189007327777603740692841 * 461689613560608128190499767533974129373760834628944704238391197939044997405327434820182252539361991 := rfl
  have hBridge23 : ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH1) = N3.frac (4244035955967329964160114499557520137805803004743491727673601124064437088967412359944460300889251054307660080944475975) (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 + (4244035955967329964160114499557520137805803004743491727673601124064437088967412359944460300889251054307660080944475975 : Int) * 1) * (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) = (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452 : Int) * 1 * 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH1)) = N3.frac (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452) (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452 : Int) * 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 = (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452 : Int) * 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P06LogY ^ 2) * q11EdgeS002G018082P06LogH1)) = q11EdgeS002G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 0 5 q11EdgeS002G018082P06LogH1 q11EdgeS002G018082P06LogH0 q11EdgeS002G018082P06LogH1_exact hBridge32
theorem q11EdgeS002G018082P06LogP0_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P06LogP0 := by
  have hBridge1 : q11EdgeS002G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P06LogP1_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P06LogP1 := by
  have hBridge1 : q11EdgeS002G018082P06LogP1 = N3.frac (82728153084758258025) (1189007327777603740692841) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82728153084758258025 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP0 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82728153084758258025 : Int) * 1189007327777603740692841 = (82728153084758258025 : Int) * 1189007327777603740692841 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP0 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 0 q11EdgeS002G018082P06LogP0 q11EdgeS002G018082P06LogP1 q11EdgeS002G018082P06LogP0_exact hBridge19
theorem q11EdgeS002G018082P06LogP2_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P06LogP2 := by
  have hBridge1 : q11EdgeS002G018082P06LogP2 = N3.frac (6843947312815197282995317953432476900625) (1413738425508838019977459588431513106130708651281) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP1 = N3.frac (82728153084758258025) (1189007327777603740692841) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1413738425508838019977459588431513106130708651281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82728153084758258025 : Int) * (82728153084758258025 : Int) * (1413738425508838019977459588431513106130708651281 : Int) = (6843947312815197282995317953432476900625 : Int) * 1189007327777603740692841 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP1 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (6843947312815197282995317953432476900625) (1413738425508838019977459588431513106130708651281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1413738425508838019977459588431513106130708651281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1413738425508838019977459588431513106130708651281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6843947312815197282995317953432476900625 : Int) * 1413738425508838019977459588431513106130708651281 = (6843947312815197282995317953432476900625 : Int) * 1413738425508838019977459588431513106130708651281 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP1 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 1 q11EdgeS002G018082P06LogP1 q11EdgeS002G018082P06LogP2 q11EdgeS002G018082P06LogP1_exact hBridge19
theorem q11EdgeS002G018082P06LogP3_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P06LogP3 := by
  have hBridge1 : q11EdgeS002G018082P06LogP3 = N3.frac (566187120998595553801916842388604928167815607183026033765625) (1680945347490780397046251617348109655148349609970130883938167703602179321) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP2 = N3.frac (6843947312815197282995317953432476900625) (1413738425508838019977459588431513106130708651281) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (1413738425508838019977459588431513106130708651281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1680945347490780397046251617348109655148349609970130883938167703602179321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6843947312815197282995317953432476900625 : Int) * (82728153084758258025 : Int) * (1680945347490780397046251617348109655148349609970130883938167703602179321 : Int) = (566187120998595553801916842388604928167815607183026033765625 : Int) * 1413738425508838019977459588431513106130708651281 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP2 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (566187120998595553801916842388604928167815607183026033765625) (1680945347490780397046251617348109655148349609970130883938167703602179321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1680945347490780397046251617348109655148349609970130883938167703602179321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1680945347490780397046251617348109655148349609970130883938167703602179321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (566187120998595553801916842388604928167815607183026033765625 : Int) * 1680945347490780397046251617348109655148349609970130883938167703602179321 = (566187120998595553801916842388604928167815607183026033765625 : Int) * 1680945347490780397046251617348109655148349609970130883938167703602179321 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP2 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 2 q11EdgeS002G018082P06LogP2 q11EdgeS002G018082P06LogP3 q11EdgeS002G018082P06LogP2_exact hBridge19
theorem q11EdgeS002G018082P06LogP4_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P06LogP4 := by
  have hBridge1 : q11EdgeS002G018082P06LogP4 = N3.frac (46839614820590359852075565842162031420787693048259582458586755110824206125390625) (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP3 = N3.frac (566187120998595553801916842388604928167815607183026033765625) (1680945347490780397046251617348109655148349609970130883938167703602179321) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (1680945347490780397046251617348109655148349609970130883938167703602179321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566187120998595553801916842388604928167815607183026033765625 : Int) * (82728153084758258025 : Int) * (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 : Int) = (46839614820590359852075565842162031420787693048259582458586755110824206125390625 : Int) * 1680945347490780397046251617348109655148349609970130883938167703602179321 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP3 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (46839614820590359852075565842162031420787693048259582458586755110824206125390625) (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46839614820590359852075565842162031420787693048259582458586755110824206125390625 : Int) * 1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 = (46839614820590359852075565842162031420787693048259582458586755110824206125390625 : Int) * 1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP3 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 3 q11EdgeS002G018082P06LogP3 q11EdgeS002G018082P06LogP4 q11EdgeS002G018082P06LogP3_exact hBridge19
theorem q11EdgeS002G018082P06LogP5_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P06LogP5 := by
  have hBridge1 : q11EdgeS002G018082P06LogP5 = N3.frac (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625) (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP4 = N3.frac (46839614820590359852075565842162031420787693048259582458586755110824206125390625) (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46839614820590359852075565842162031420787693048259582458586755110824206125390625 : Int) * (82728153084758258025 : Int) * (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 : Int) = (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625 : Int) * 1998656335760208347145020638675212681271691924800626425274420770298896092663755129091698062940961 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP4 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625) (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625 : Int) * 2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 = (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625 : Int) * 2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP4 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 4 q11EdgeS002G018082P06LogP4 q11EdgeS002G018082P06LogP5 q11EdgeS002G018082P06LogP4_exact hBridge19
theorem q11EdgeS002G018082P06LogP6_exact : (q11EdgeS002G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P06LogP6 := by
  have hBridge1 : q11EdgeS002G018082P06LogP6 = N3.frac (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625) (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041) := rfl
  have hBridge2 : q11EdgeS002G018082P06LogP5 = N3.frac (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625) (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201) := rfl
  have hBridge3 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hInt4 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge8 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge10 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge9.trans hBridge8
  have hInt11 : (2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3874954825308910998922776581721776027617577534034735757478965707785456946975578342957269097666015625 : Int) * (82728153084758258025 : Int) * (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 : Int) = (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625 : Int) * 2376417028928022482848573879194672333770694646847346459998830449073382364620533276265239870271645781509914850420218360201 * 1189007327777603740692841 := rfl
  have hBridge15 : (q11EdgeS002G018082P06LogP5 * (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625) (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625 : Int) * 2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 = (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625 : Int) * 2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 := rfl
  have hBridge19 : (q11EdgeS002G018082P06LogP5 * (q11EdgeS002G018082P06LogY ^ 2)) = q11EdgeS002G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06LogY ^ 2) 5 q11EdgeS002G018082P06LogP5 q11EdgeS002G018082P06LogP6 q11EdgeS002G018082P06LogP5_exact hBridge19
def q11EdgeS002G018082P06LogPositive : QI := ⟨((743780218895 : Rat) / 1099511627776), ((743780218897 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082P06LogPositive_exact : logPos q11EdgeS002G018082P06LogArgument q11EdgeS002G018082P06LogK = q11EdgeS002G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P06LogArgument q11EdgeS002G018082P06LogK q11EdgeS002G018082P06LogDown q11EdgeS002G018082P06LogUp q11EdgeS002G018082P06LogY q11EdgeS002G018082P06LogH0 q11EdgeS002G018082P06LogP6 q11EdgeS002G018082P06LogPositive
    q11EdgeS002G018082P06LogDown_exact q11EdgeS002G018082P06LogUp_exact q11EdgeS002G018082P06LogY_exact q11EdgeS002G018082P06LogH0_exact q11EdgeS002G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06LogDown = N3.frac (540660312083) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082P06LogUp = N3.frac (1081320624167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P06LogY = N3.frac (-9095501805) (1090416125971) := rfl
  have hBridge7 : q11EdgeS002G018082P06LogH0 = N3.frac (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452) (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477) := rfl
  have hBridge8 : q11EdgeS002G018082P06LogP6 = N3.frac (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625) (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540660312083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540660312082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1090416125971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090416125970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9095501805 : Int) * 1 < (0 : Int) * 1090416125971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9095501804 rfl
  have hBridge16 : q11EdgeS002G018082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P06LogY) = N3.frac (9095501805) (1090416125971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9095501805) (1090416125971))
  have hInt18 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9095501805 : Int) * (182988355263413698509304348812489327220481293610250420911637618179774506512870029684783414471217614427317751142437758211452 : Int) * (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) = (-1664370915592360545253103513918346282277123239000767669903809701660039838480793610728351127357022932571462646824583441912415237670860 : Int) * 1090416125971 * 182984111227457731179340188697989769700343487807245677419909944578650442075781062272423470010916725176263443482356813735477 := rfl
  have hBridge22 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0) = N3.frac (-1664370915592360545253103513918346282277123239000767669903809701660039838480793610728351127357022932571462646824583441912415237670860) (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1664370915592360545253103513918346282277123239000767669903809701660039838480793610728351127357022932571462646824583441912415237670860 : Int) * (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) = (-3328741831184721090506207027836692564554246478001535339807619403320079676961587221456702254714045865142925293649166883824830475341720 : Int) * 1 * 199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) = N3.frac (-3328741831184721090506207027836692564554246478001535339807619403320079676961587221456702254714045865142925293649166883824830475341720) (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3081055010844955051794500250052804778316984531206820605065614910630102429100852009585475709992446702430428895758747223316777429643786326953553205527146555811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9095501805 : Int) * (320567855984678282301017775015953285207480971035058489714450122000524572454915043673940242939860239254725702617431640625 : Int) * (3081055010844955051794500250052804778316984531206820605065614910630102429100852009585475709992446702430428895758747223316777429643786326953553205527146555811 : Int) = (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 1090416125971 * 2825577261250900458868283798069935191384919642830908825634619481566165313723790988472107068469874965345161512911958628894327476115959260640021041 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) = N3.frac (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125) (3081055010844955051794500250052804778316984531206820605065614910630102429100852009585475709992446702430428895758747223316777429643786326953553205527146555811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1090416125971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9095501805 : Int) * (-9095501805 : Int) * (1189007327777603740692841 : Int) = (82728153084758258025 : Int) * 1090416125971 * 1090416125971 := rfl
  have hBridge37 : (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) = N3.frac (82728153084758258025) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P06LogY ^ 2) = (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogY) := pow_two q11EdgeS002G018082P06LogY
  have hBridge39 : (q11EdgeS002G018082P06LogY ^ 2) = N3.frac (82728153084758258025) (1189007327777603740692841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1189007327777603740692841 - (82728153084758258025 : Int) * 1) * (1189007327777603740692841 : Int) = (1188924599624518982434816 : Int) * 1 * 1189007327777603740692841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2)) = N3.frac (1188924599624518982434816) (1189007327777603740692841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3081055010844955051794500250052804778316984531206820605065614910630102429100852009585475709992446702430428895758747223316777429643786326953553205527146555811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1189007327777603740692841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3080840638750986410998873578600475511248738455742021043083425102634049663784380670325786132824082408007538725880641513746463722745809587885979287905722433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1188924599624518982434816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 1189007327777603740692841 * (3080840638750986410998873578600475511248738455742021043083425102634049663784380670325786132824082408007538725880641513746463722745809587885979287905722433536 : Int) = (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 3081055010844955051794500250052804778316984531206820605065614910630102429100852009585475709992446702430428895758747223316777429643786326953553205527146555811 * (1188924599624518982434816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))) = N3.frac (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125) (3080840638750986410998873578600475511248738455742021043083425102634049663784380670325786132824082408007538725880641513746463722745809587885979287905722433536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3080840638750986410998873578600475511248738455742021043083425102634049663784380670325786132824082408007538725880641513746463722745809587885979287905722433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * (1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 : Int) = (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 1 * 3080840638750986410998873578600475511248738455742021043083425102634049663784380670325786132824082408007538725880641513746463722745809587885979287905722433536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2)))) = N3.frac (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125) (1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G018082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G018082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1081320624167 : Int) * 549755813888 - (540660312083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081320624166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540660312083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1081320624166 : Int) = (1 : Int) * 1099511627776 * (540660312083 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) / q11EdgeS002G018082P06LogDown) = N3.frac (1) (1081320624166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3328741831184721090506207027836692564554246478001535339807619403320079676961587221456702254714045865142925293649166883824830475341720 : Int) * 1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 - (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167) * (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) = (-1978811524447341339328311712034366234585996876658600068407362782659538376793744305914784978101777696890394988476705226278738634888082876884411088445122427385 : Int) * 199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 * 1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) = N3.frac (-1978811524447341339328311712034366234585996876658600068407362782659538376793744305914784978101777696890394988476705226278738634888082876884411088445122427385) (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1978811524447341339328311712034366234585996876658600068407362782659538376793744305914784978101777696890394988476705226278738634888082876884411088445122427385 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) * (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Int) = (38259990011208260795286530443370620612641183798141550159433827453926121842444728300148232196470875515577779997972688375712674515693137914297849653961944476945208427606820531 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogK : Rat) * L2.lo)) = N3.frac (38259990011208260795286530443370620612641183798141550159433827453926121842444728300148232196470875515577779997972688375712674515693137914297849653961944476945208427606820531) (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3328741831184721090506207027836692564554246478001535339807619403320079676961587221456702254714045865142925293649166883824830475341720 : Int) * 1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 + (2915725512733621369013206725994687009400322971552527211478355019238241459710533060857977311121637312589089482936742711768798828125 : Int) * 199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167) * (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) = (-1978811524447341339328311263012637273608306048624764265225563335009800757704553738248112015412592901468303616348199313546592496168302504626033476050102896135 : Int) * 199528825678891024835729265591970123192039023522795105156053752391149328963679721527063105994880712544991266167339826322154071503773167 * 1540420319375493205499436789300237755624369227871010521541712551317024831892190335162893066412041204003769362940320756873231861372904793942989643952861216768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) = N3.frac (-1978811524447341339328311263012637273608306048624764265225563335009800757704553738248112015412592901468303616348199313546592496168302504626033476050102896135) (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081320624166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1978811524447341339328311263012637273608306048624764265225563335009800757704553738248112015412592901468303616348199313546592496168302504626033476050102896135 : Int) * 1081320624166 + (1 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) * (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) = (-1978811524337649207373095653512812509700771999431945227326532335054071881808481012775939218513121129413750758261554268196914951544690127361143710563082552839 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 * 1081320624166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) / q11EdgeS002G018082P06LogDown)) = N3.frac (-1978811524337649207373095653512812509700771999431945227326532335054071881808481012775939218513121129413750758261554268196914951544690127361143710563082552839) (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1978811524337649207373095653512812509700771999431945227326532335054071881808481012775939218513121129413750758261554268196914951544690127361143710563082552839 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136) * (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Int) = (38259990011260566079821856649155163984656508157082997011290014739421657838473616601802216586560079933418826806372307540556288104164453988575015177113224662491897557714876749 : Int) * 118612364591912976823456632776118307183076430546067810158711866451410912055698655807542766113727172708290240946404698279238853325713669133610202584370313691136 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) / q11EdgeS002G018082P06LogDown)) + ((q11EdgeS002G018082P06LogK : Rat) * L2.hi)) = N3.frac (38259990011260566079821856649155163984656508157082997011290014739421657838473616601802216586560079933418826806372307540556288104164453988575015177113224662491897557714876749) (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743780218895 : Int) * 56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 ≤ (38259990011208260795286530443370620612641183798141550159433827453926121842444728300148232196470875515577779997972688375712674515693137914297849653961944476945208427606820531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49470433375457678958106781681400515922134461391710196141742359933760864093479458725078450346093680181518834036477819054543267447704767561110019175663662201568698159706669056 rfl
  have hInt115 : (38259990011208260795286530443370620612641183798141550159433827453926121842444728300148232196470875515577779997972688375712674515693137914297849653961944476945208427606820531 : Int) * 1099511627776 < ((743780218895 : Int)+1) * 56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7088349484303071251442470245078016479463720593223566484291359344293808174290667525924226671941814006928279451912482783014932113277778832098581147236305798431301840293330943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogK : Rat) * L2.lo))) = N3.frac (743780218895) 1099511627776 := root129_rdn_cert (743780218895 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743780218897 : Int)-1) * 56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 < (38259990011260566079821856649155163984656508157082997011290014739421657838473616601802216586560079933418826806372307540556288104164453988575015177113224662491897557714876749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50421919056420285045870759860363195036870207763763642848020258431030640296965822337151484633278017924346577983774766355034392200202608115352108761459168094123041184204980223 rfl
  have hInt119 : (38259990011260566079821856649155163984656508157082997011290014739421657838473616601802216586560079933418826806372307540556288104164453988575015177113224662491897557714876749 : Int) * 1099511627776 ≤ (743780218897 : Int) * 56558782859760750209549251926478532401598181984933762626033719278054672267770126251002677018035494188447113488390301837558199560982546393208600322899968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6136863803340465163678492066115337364727974221170119778013460847024031970804303913851192384757476264100535504615535482523807360779938277856491561440799905876958815795019776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) / q11EdgeS002G018082P06LogDown)) + ((q11EdgeS002G018082P06LogK : Rat) * L2.hi))) = N3.frac (743780218897) 1099511627776 := root129_rup_cert (743780218897 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P06LogPositive.lo = N3.frac (743780218895) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G018082P06LogPositive.hi = N3.frac (743780218897) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743780218895 : Int) * 1099511627776 = (743780218895 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogK : Rat) * L2.lo))) = q11EdgeS002G018082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743780218897 : Int) * 1099511627776 = (743780218897 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P06LogY * q11EdgeS002G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P06LogY) * q11EdgeS002G018082P06LogP6) / ((1 : Rat) - (q11EdgeS002G018082P06LogY ^ 2))))) + ((q11EdgeS002G018082P06LogUp - q11EdgeS002G018082P06LogDown) / q11EdgeS002G018082P06LogDown)) + ((q11EdgeS002G018082P06LogK : Rat) * L2.hi))) = q11EdgeS002G018082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P06LogValue : QI := ⟨((743780218895 : Rat) / 1099511627776), ((743780218897 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G018082P06LogValue_exact : logI q11EdgeS002G018082P06LogArgument = q11EdgeS002G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P06LogArgument q11EdgeS002G018082P06LogK q11EdgeS002G018082P06LogPositive q11EdgeS002G018082P06LogValue q11EdgeS002G018082P06LogK_exact q11EdgeS002G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06LogArgument = N3.frac (12143027647244460886698271973311154605041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (12143027647244460886698271973311154605041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12143027647244460886698271973311154605040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P06LogPositive.lo = N3.frac (743780218895) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082P06LogPositive.hi = N3.frac (743780218897) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G018082P06LogValue.lo = N3.frac (743780218895) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082P06LogValue.hi = N3.frac (743780218897) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743780218895 : Int) * 1099511627776 = (743780218895 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082P06LogPositive.lo = q11EdgeS002G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (743780218897 : Int) * 1099511627776 = (743780218897 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G018082P06LogPositive.hi = q11EdgeS002G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P06AtanMagnitude : Rat := ((36453387400810277107 : Rat) / 4513960693750000000)
def q11EdgeS002G018082P06AtanReduced : Rat := ((4513960693750000000 : Rat) / 36453387400810277107)
def q11EdgeS002G018082P06AtanRatio : Rat := ((4513960693750000000 : Rat) / 36453387400810277107)
def q11EdgeS002G018082P06AtanDown : Rat := ((136150646729 : Rat) / 1099511627776)
def q11EdgeS002G018082P06AtanUp : Rat := ((68075323365 : Rat) / 549755813888)
def q11EdgeS002G018082P06AtanIndex : Nat := 0
theorem q11EdgeS002G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P06AtanArgument = q11EdgeS002G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P06AtanArgument = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (0 : Int) * 4513960693750000000 ≤ (36453387400810277107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36453387400810277107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P06AtanMagnitude = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36453387400810277107 : Int) * 4513960693750000000 = (36453387400810277107 : Int) * 4513960693750000000 := rfl
  have hBridge11 : q11EdgeS002G018082P06AtanArgument = q11EdgeS002G018082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P06AtanMagnitude = q11EdgeS002G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P06AtanMagnitude = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (1 : Int) * 4513960693750000000 < (36453387400810277107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31939426707060277106 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4513960693750000000 * (36453387400810277107 : Int) = (4513960693750000000 : Int) * 1 * (36453387400810277107 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P06AtanMagnitude) = N3.frac (4513960693750000000) (36453387400810277107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P06AtanReduced = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hInt14 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4513960693750000000 : Int) * 36453387400810277107 = (4513960693750000000 : Int) * 36453387400810277107 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P06AtanMagnitude) = q11EdgeS002G018082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P06AtanIndex_exact : atIdx q11EdgeS002G018082P06AtanReduced = q11EdgeS002G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P06AtanReduced = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36453387400810277107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36453387400810277106 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4513960693750000000 : Int) * 8 < (1 : Int) * 36453387400810277107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341701850810277106 rfl
  have hBridge13 : q11EdgeS002G018082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P06AtanIndex]
theorem q11EdgeS002G018082P06AtanRatio_exact : (q11EdgeS002G018082P06AtanReduced - (q11EdgeS002G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P06AtanReduced * ((q11EdgeS002G018082P06AtanIndex : Rat) / 4)) = q11EdgeS002G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P06AtanReduced = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4513960693750000000 : Int) * 1 - (0 : Int) * 36453387400810277107) * (36453387400810277107 : Int) = (4513960693750000000 : Int) * 36453387400810277107 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P06AtanReduced - ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4513960693750000000) (36453387400810277107) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4513960693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36453387400810277107 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P06AtanReduced * ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P06AtanReduced * ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4513960693750000000 : Int) * 1 * (36453387400810277107 : Int) = (4513960693750000000 : Int) * 36453387400810277107 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P06AtanReduced - ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P06AtanReduced * ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4513960693750000000) (36453387400810277107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P06AtanRatio = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hInt35 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36453387400810277107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4513960693750000000 : Int) * 36453387400810277107 = (4513960693750000000 : Int) * 36453387400810277107 := rfl
  have hBridge38 : ((q11EdgeS002G018082P06AtanReduced - ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P06AtanReduced * ((q11EdgeS002G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P06AtanDown_exact : rdn q11EdgeS002G018082P06AtanRatio = q11EdgeS002G018082P06AtanDown := by
  have hBridge1 : q11EdgeS002G018082P06AtanRatio = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hInt2 : 0 < (36453387400810277107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136150646729 : Int) * 36453387400810277107 ≤ (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18845162852246866997 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 < ((136150646729 : Int)+1) * 36453387400810277107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17608224548563410109 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P06AtanRatio) = N3.frac (136150646729) 1099511627776 := root129_rdn_cert (136150646729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136150646729 : Int) * 1099511627776 = (136150646729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P06AtanRatio) = q11EdgeS002G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P06AtanUp_exact : rup q11EdgeS002G018082P06AtanRatio = q11EdgeS002G018082P06AtanUp := by
  have hBridge1 : q11EdgeS002G018082P06AtanRatio = N3.frac (4513960693750000000) (36453387400810277107) := rfl
  have hInt2 : 0 < (36453387400810277107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136150646730 : Int)-1) * 36453387400810277107 < (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18845162852246866996 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 ≤ (136150646730 : Int) * 36453387400810277107 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17608224548563410110 rfl
  have hBridge5 : (rup q11EdgeS002G018082P06AtanRatio) = N3.frac (136150646730) 1099511627776 := root129_rup_cert (136150646730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P06AtanUp = N3.frac (68075323365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136150646730 : Int) * 549755813888 = (68075323365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P06AtanRatio) = q11EdgeS002G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P06AtanH0 : Rat := ((8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G018082P06AtanH1 : Rat := ((2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G018082P06AtanH2 : Rat := ((1211172475219706708238693367134773386389448529617046646146010504643089218293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G018082P06AtanH3 : Rat := ((142984751245928746583329145581848985992687236974495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G018082P06AtanH4 : Rat := ((13131351028318396296172967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P06AtanP1 : Rat := ((18536998604724958399441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G018082P06AtanP2 : Rat := ((343620317271575054493317347441648056509112481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G018082P06AtanP3 : Rat := ((6369689341818334309248457256485390694400508044766051030057196523121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G018082P06AtanP4 : Rat := ((118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G018082P06AtanP5 : Rat := ((2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G018082P06AtanP6 : Rat := ((40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G018082P06AtanH6_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 6 0 = q11EdgeS002G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P06AtanH5_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 5 1 = q11EdgeS002G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18536998604724958399441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH6)) = q11EdgeS002G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 5 0 q11EdgeS002G018082P06AtanH6 q11EdgeS002G018082P06AtanH5 q11EdgeS002G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_13eef3e55ce01757 : q11EdgeS002G018082P06AtanH4 = N3.frac (13131351028318396296172967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanH4_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 4 2 = q11EdgeS002G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH4 = N3.frac (13131351028318396296172967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13eef3e55ce01757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18536998604724958399441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18536998604724958399441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH5) = N3.frac (-18536998604724958399441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18536998604724958399441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13131351028318396296172967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH5)) = N3.frac (13131351028318396296172967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13131351028318396296172967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13131351028318396296172967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH5)) = q11EdgeS002G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 4 1 q11EdgeS002G018082P06AtanH5 q11EdgeS002G018082P06AtanH4 q11EdgeS002G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0eedaa63244dda5b : q11EdgeS002G018082P06AtanH3 = N3.frac (142984751245928746583329145581848985992687236974495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanH3_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 3 3 = q11EdgeS002G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH3 = N3.frac (142984751245928746583329145581848985992687236974495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eedaa63244dda5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH4 = N3.frac (13131351028318396296172967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13eef3e55ce01757
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18536998604724958399441 : Int) * (13131351028318396296172967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-243415835690091759833664693866147564750012111447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH4) = N3.frac (-243415835690091759833664693866147564750012111447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-243415835690091759833664693866147564750012111447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142984751245928746583329145581848985992687236974495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH4)) = N3.frac (142984751245928746583329145581848985992687236974495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142984751245928746583329145581848985992687236974495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142984751245928746583329145581848985992687236974495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH4)) = q11EdgeS002G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 3 2 q11EdgeS002G018082P06AtanH4 q11EdgeS002G018082P06AtanH3 q11EdgeS002G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be7163c81f8e8a79 : q11EdgeS002G018082P06AtanH2 = N3.frac (1211172475219706708238693367134773386389448529617046646146010504643089218293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanH2_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 2 4 = q11EdgeS002G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH2 = N3.frac (1211172475219706708238693367134773386389448529617046646146010504643089218293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be7163c81f8e8a79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH3 = N3.frac (142984751245928746583329145581848985992687236974495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eedaa63244dda5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18536998604724958399441 : Int) * (142984751245928746583329145581848985992687236974495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2650508134342726432506360176013829015799562183551458366452518570539257295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH3) = N3.frac (-2650508134342726432506360176013829015799562183551458366452518570539257295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2650508134342726432506360176013829015799562183551458366452518570539257295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211172475219706708238693367134773386389448529617046646146010504643089218293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH3)) = N3.frac (1211172475219706708238693367134773386389448529617046646146010504643089218293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211172475219706708238693367134773386389448529617046646146010504643089218293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211172475219706708238693367134773386389448529617046646146010504643089218293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH3)) = q11EdgeS002G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 2 3 q11EdgeS002G018082P06AtanH3 q11EdgeS002G018082P06AtanH2 q11EdgeS002G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8178f0558927170a : q11EdgeS002G018082P06AtanH1 = N3.frac (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanH1_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 1 5 = q11EdgeS002G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH1 = N3.frac (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8178f0558927170a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH2 = N3.frac (1211172475219706708238693367134773386389448529617046646146010504643089218293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be7163c81f8e8a79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18536998604724958399441 : Int) * (1211172475219706708238693367134773386389448529617046646146010504643089218293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22451502483228977502992367055387527654980768300172184394133303725997729224378418921627457138174213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH2) = N3.frac (-22451502483228977502992367055387527654980768300172184394133303725997729224378418921627457138174213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22451502483228977502992367055387527654980768300172184394133303725997729224378418921627457138174213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH2)) = N3.frac (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH2)) = q11EdgeS002G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 1 4 q11EdgeS002G018082P06AtanH2 q11EdgeS002G018082P06AtanH1 q11EdgeS002G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2806cdeb6cdd42be : q11EdgeS002G018082P06AtanH0 = N3.frac (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanH0_exact : hsum (-q11EdgeS002G018082P06AtanDown ^ 2) 0 6 = q11EdgeS002G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge8 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (-18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P06AtanH0 = N3.frac (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2806cdeb6cdd42be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P06AtanH1 = N3.frac (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8178f0558927170a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18536998604724958399441 : Int) * (2444613524005422167663257703570445164711142955021761764894699753308666054052261416354893753273571067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-45315797483580274318019255479252243885753350178083680437243944996483959900131866504594224901567670774874607702938686573547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH1) = N3.frac (-45315797483580274318019255479252243885753350178083680437243944996483959900131866504594224901567670774874607702938686573547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-45315797483580274318019255479252243885753350178083680437243944996483959900131866504594224901567670774874607702938686573547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH1)) = N3.frac (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P06AtanDown ^ 2)) * q11EdgeS002G018082P06AtanH1)) = q11EdgeS002G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P06AtanDown ^ 2) 0 5 q11EdgeS002G018082P06AtanH1 q11EdgeS002G018082P06AtanH0 q11EdgeS002G018082P06AtanH1_exact hBridge33
theorem q11EdgeS002G018082P06AtanP0_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0de373b2eed64b5 : q11EdgeS002G018082P06AtanP1 = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP1_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP1 = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0de373b2eed64b5
  have hBridge2 : q11EdgeS002G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP0 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18536998604724958399441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18536998604724958399441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP0 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 0 q11EdgeS002G018082P06AtanP0 q11EdgeS002G018082P06AtanP1 q11EdgeS002G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94e17487eb4b4079 : q11EdgeS002G018082P06AtanP2 = N3.frac (343620317271575054493317347441648056509112481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP2_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP2 = N3.frac (343620317271575054493317347441648056509112481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94e17487eb4b4079
  have hBridge2 : q11EdgeS002G018082P06AtanP1 = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0de373b2eed64b5
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18536998604724958399441 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (343620317271575054493317347441648056509112481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP1 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (343620317271575054493317347441648056509112481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343620317271575054493317347441648056509112481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (343620317271575054493317347441648056509112481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP1 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 1 q11EdgeS002G018082P06AtanP1 q11EdgeS002G018082P06AtanP2 q11EdgeS002G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1e0345ae7a3506b : q11EdgeS002G018082P06AtanP3 = N3.frac (6369689341818334309248457256485390694400508044766051030057196523121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP3_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP3 = N3.frac (6369689341818334309248457256485390694400508044766051030057196523121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1e0345ae7a3506b
  have hBridge2 : q11EdgeS002G018082P06AtanP2 = N3.frac (343620317271575054493317347441648056509112481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94e17487eb4b4079
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343620317271575054493317347441648056509112481 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6369689341818334309248457256485390694400508044766051030057196523121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP2 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (6369689341818334309248457256485390694400508044766051030057196523121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6369689341818334309248457256485390694400508044766051030057196523121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6369689341818334309248457256485390694400508044766051030057196523121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP2 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 2 q11EdgeS002G018082P06AtanP2 q11EdgeS002G018082P06AtanP3 q11EdgeS002G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8d236d04a81d0d1c : q11EdgeS002G018082P06AtanP4 = N3.frac (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP4_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP4 = N3.frac (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d236d04a81d0d1c
  have hBridge2 : q11EdgeS002G018082P06AtanP3 = N3.frac (6369689341818334309248457256485390694400508044766051030057196523121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1e0345ae7a3506b
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6369689341818334309248457256485390694400508044766051030057196523121 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP3 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP3 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 3 q11EdgeS002G018082P06AtanP3 q11EdgeS002G018082P06AtanP4 q11EdgeS002G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_94ded580cfe189af : q11EdgeS002G018082P06AtanP5 = N3.frac (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP5_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP5 = N3.frac (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94ded580cfe189af
  have hBridge2 : q11EdgeS002G018082P06AtanP4 = N3.frac (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d236d04a81d0d1c
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118074922441817901702324972842044775144756959097531205323913854721292025297169390309975361 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP4 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP4 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 4 q11EdgeS002G018082P06AtanP4 q11EdgeS002G018082P06AtanP5 q11EdgeS002G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bdd24dae9874974a : q11EdgeS002G018082P06AtanP6 = N3.frac (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanP6_exact : (q11EdgeS002G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P06AtanP6 = N3.frac (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bdd24dae9874974a
  have hBridge2 : q11EdgeS002G018082P06AtanP5 = N3.frac (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94ded580cfe189af
  have hBridge3 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136150646729 : Int) * (136150646729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18536998604724958399441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P06AtanDown ^ 2) = (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanDown) := pow_two q11EdgeS002G018082P06AtanDown
  have hBridge10 : (q11EdgeS002G018082P06AtanDown ^ 2) = N3.frac (18536998604724958399441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2188754672556986121865747762591820490903866221808820797086121019211025208090474141130537597718373596566706173201 : Int) * (18536998604724958399441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P06AtanP5 * (q11EdgeS002G018082P06AtanDown ^ 2)) = N3.frac (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P06AtanP5 * (q11EdgeS002G018082P06AtanDown ^ 2)) = q11EdgeS002G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P06AtanDown ^ 2) 5 q11EdgeS002G018082P06AtanP5 q11EdgeS002G018082P06AtanP6 q11EdgeS002G018082P06AtanP5_exact hBridge19
def q11EdgeS002G018082P06AtanSeries : QI := ⟨((19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Rat) / (45045 * 2 ^ 520)), ((19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G018082P06AtanShifted : QI := ⟨((19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Rat) / (45045 * 2 ^ 520)), ((19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G018082P06AtanPositive : QI := ⟨((4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G018082P06AtanValue : QI := ⟨((1591647732733 : Rat) / 1099511627776), ((1591647732735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e11716cb2695aeb : q11EdgeS002G018082P06AtanSeries.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e5b0a883d017bbf : q11EdgeS002G018082P06AtanSeries.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanSeries_exact : atser q11EdgeS002G018082P06AtanRatio = q11EdgeS002G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P06AtanRatio q11EdgeS002G018082P06AtanDown q11EdgeS002G018082P06AtanUp q11EdgeS002G018082P06AtanH0 q11EdgeS002G018082P06AtanP6 q11EdgeS002G018082P06AtanSeries
    q11EdgeS002G018082P06AtanDown_exact q11EdgeS002G018082P06AtanUp_exact q11EdgeS002G018082P06AtanH0_exact q11EdgeS002G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06AtanDown = N3.frac (136150646729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P06AtanUp = N3.frac (68075323365) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G018082P06AtanH0 = N3.frac (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2806cdeb6cdd42be
  have hBridge7 : q11EdgeS002G018082P06AtanP6 = N3.frac (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bdd24dae9874974a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136150646729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136150646729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (136150646729 : Int) * (8902180030087557988839740675511183900666677221975175791520990725416860050388222872887126924214109915150529883182631377974293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1212037568394409698676821257307495020748220998031413274799047361844316353980840071668572690150459635014835958982356082931208437886537597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) = N3.frac (1212037568394409698676821257307495020748220998031413274799047361844316353980840071668572690150459635014835958982356082931208437886537597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136150646729 : Int) * (40572942311274084935658662856351342132352755888756919226032899213840979594504381107312848527947798627797276781549793171517131087580641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) = N3.frac (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat)) = N3.frac (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1212037568394409698676821257307495020748220998031413274799047361844316353980840071668572690150459635014835958982356082931208437886537597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) - ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat))) = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1212037568394409698676821257307495020748220998031413274799047361844316353980840071668572690150459635014835958982356082931208437886537597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5524032335378374691967603301483605656566973628619717732497993360995325039954663661984533478411308414326457990513019995218245419676775412090373289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19048425640093281606846310636579203405859237249051216407052187844756351388146465234128960856242967411668358568859393343935070246846151029097705750164133020734321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) + ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat))) = N3.frac (19048425640093281606846310636579203405859237249051216407052187844756351388146465234128960856242967411668358568859393343935070246846151029097705750164133020734321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68075323365 : Int) * 1099511627776 - (136150646729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G018082P06AtanUp - q11EdgeS002G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19048425640093281606846310636579203405859237249051216407052187844756351388146465234128960856242967411668358568859393343935070246846151029097705750164133020734321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) + ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P06AtanUp - q11EdgeS002G018082P06AtanDown)) = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P06AtanSeries.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e11716cb2695aeb
  have hBridge52 : q11EdgeS002G018082P06AtanSeries.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5b0a883d017bbf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) - ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat))) = q11EdgeS002G018082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanH0) + ((q11EdgeS002G018082P06AtanDown * q11EdgeS002G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P06AtanUp - q11EdgeS002G018082P06AtanDown)) = q11EdgeS002G018082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c0edc87ff3514d50 : q11EdgeS002G018082P06AtanShifted.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3dc922ce7f9e6545 : q11EdgeS002G018082P06AtanShifted.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanShifted_exact : atanS q11EdgeS002G018082P06AtanReduced = q11EdgeS002G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P06AtanReduced q11EdgeS002G018082P06AtanRatio q11EdgeS002G018082P06AtanIndex q11EdgeS002G018082P06AtanSeries q11EdgeS002G018082P06AtanShifted
    q11EdgeS002G018082P06AtanIndex_exact q11EdgeS002G018082P06AtanRatio_exact q11EdgeS002G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06AtanSeries.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e11716cb2695aeb
  have hBridge5 : q11EdgeS002G018082P06AtanSeries.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e5b0a883d017bbf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P06AtanSeries.lo) = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P06AtanSeries.hi) = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P06AtanShifted.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0edc87ff3514d50
  have hBridge17 : q11EdgeS002G018082P06AtanShifted.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dc922ce7f9e6545
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P06AtanSeries.lo) = q11EdgeS002G018082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P06AtanSeries.hi) = q11EdgeS002G018082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3d7d858236ffab51 : q11EdgeS002G018082P06AtanPositive.lo = N3.frac (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e45efd9fdd9e2aaf : q11EdgeS002G018082P06AtanPositive.hi = N3.frac (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P06AtanPositive_exact : atanP q11EdgeS002G018082P06AtanMagnitude = q11EdgeS002G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P06AtanMagnitude q11EdgeS002G018082P06AtanReduced q11EdgeS002G018082P06AtanShifted q11EdgeS002G018082P06AtanPositive
    q11EdgeS002G018082P06AtanReduced_exact q11EdgeS002G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06AtanMagnitude = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (1 : Int) * 4513960693750000000 < (36453387400810277107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31939426707060277106 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P06AtanShifted.lo = N3.frac (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0edc87ff3514d50
  have hBridge24 : q11EdgeS002G018082P06AtanShifted.hi = N3.frac (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dc922ce7f9e6545
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19048425640233900770295294506641787453075270425293662010388531470246802113392790104104097198601286600080853564700287748047434008174476483162179290975754861712241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P06AtanShifted.hi) = N3.frac (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19048425640055000062762138499963867914979955861851207279805853200870140294154767631602075037065414594662968201548110990060815018279288588339345696558346733841551 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P06AtanShifted.lo) = N3.frac (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P06AtanPositive.lo = N3.frac (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7d858236ffab51
  have hBridge46 : q11EdgeS002G018082P06AtanPositive.hi = N3.frac (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e45efd9fdd9e2aaf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P06AtanShifted.hi) = q11EdgeS002G018082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P06AtanShifted.lo) = q11EdgeS002G018082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P06AtanValue_exact : atanI q11EdgeS002G018082P06AtanArgument = q11EdgeS002G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P06AtanArgument q11EdgeS002G018082P06AtanMagnitude q11EdgeS002G018082P06AtanPositive q11EdgeS002G018082P06AtanValue
    q11EdgeS002G018082P06AtanMagnitude_exact q11EdgeS002G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06AtanArgument = N3.frac (36453387400810277107) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (0 : Int) * 4513960693750000000 ≤ (36453387400810277107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36453387400810277107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P06AtanPositive.lo = N3.frac (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7d858236ffab51
  have hBridge10 : q11EdgeS002G018082P06AtanPositive.hi = N3.frac (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e45efd9fdd9e2aaf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1591647732733 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36033692188801940164285998247793201681987706304834230872602325165312826858006088536104564712846853964734893694233437746245874218231303962876931932420716480112748749737951232 rfl
  have hInt13 : (4268954709670792379725228519681627141392843227343009495034196108617474745507640592513143896170659717457658440213679510406409665873042372390247595922216922282977055204974124307 : Int) * 1099511627776 < ((1591647732733 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2912963906464832270530596599624190874549985112975362837972894868352494110322965217958233461463560201212498920036285430225957952203956846638866738572848121919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P06AtanPositive.lo) = N3.frac (1591647732733) 1099511627776 := root129_rdn_cert (1591647732733 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1591647732735 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 838855875793185336651389037028516965271927345156726677337942786075961713666660488842310707079426066284620096440709442299728785496987642915275421589195712185878453218101428223 rfl
  have hInt17 : (4268954709674204639939199047963399331956497437761310278654313916999777025927056190215161759316034788937218092745993139729586999147154330568739932086520248287425631040410624749 : Int) * 1099511627776 ≤ (1591647732735 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2110141722860448874043493560843467110960045474123470391507554407441845223514310817652027319096980988892613717289809425672475040925200507686468248916073126214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G018082P06AtanPositive.hi) = N3.frac (1591647732735) 1099511627776 := root129_rup_cert (1591647732735 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P06AtanValue.lo = N3.frac (1591647732733) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P06AtanValue.hi = N3.frac (1591647732735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591647732733 : Int) * 1099511627776 = (1591647732733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P06AtanPositive.lo) = q11EdgeS002G018082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591647732735 : Int) * 1099511627776 = (1591647732735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P06AtanPositive.hi) = q11EdgeS002G018082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P06 : EV := ⟨⟨((-738411304205 : Rat) / 1099511627776), ((-369205652101 : Rat) / 549755813888)⟩, ⟨((743780218895 : Rat) / 2199023255552), ((743780218897 : Rat) / 2199023255552)⟩, ⟨((1591647732733 : Rat) / 1099511627776), ((1591647732735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P06AtU_exact : edge q11EdgeS002G018082P06U q11EdgeS002G018082Y = q11EdgeS002G018082P06 := by
  refine q11Edge082_exact q11EdgeS002G018082P06U q11EdgeS002G018082Y q11EdgeS002G018082P06LogArgument q11EdgeS002G018082P06AtanArgument q11EdgeS002G018082P06LogValue q11EdgeS002G018082P06AtanValue q11EdgeS002G018082P06
    q11EdgeS002G018082P06LogArgument_exact q11EdgeS002G018082P06AtanArgument_exact q11EdgeS002G018082P06LogValue_exact q11EdgeS002G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P06U = N3.frac (109360162202430831321) (78572607196634645000) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (78572607196634645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78572607196634644999 rfl
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (109360162202430831321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109360162202430831321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P06LogValue.lo = N3.frac (743780218895) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082P06LogValue.hi = N3.frac (743780218897) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743780218895 : Int) * (2199023255552 : Int) = (743780218895 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) = N3.frac (743780218895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (743780218897 : Int) * (2199023255552 : Int) = (743780218897 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) = N3.frac (743780218897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P06AtanValue.lo = N3.frac (1591647732733) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P06AtanValue.hi = N3.frac (1591647732735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743780218895 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455243036657 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1455243036657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109360162202430831321 : Int) * (-1455243036657 : Int) * (172782990474752021266211799040000 : Int) = (-159145614532767516118572986733897 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159145614532767516118572986733897) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1591647732733 : Int) * (1079893690467200132913823744 : Int) = (269423823894490022381953125 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.lo) = N3.frac (269423823894490022381953125) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159145614532767516118572986733897 : Int) * 1079893690467200132913823744 + (269423823894490022381953125 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (-116037802709649112537460486733897 : Int) * 172782990474752021266211799040000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.lo)) = N3.frac (-116037802709649112537460486733897) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((743780218897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1455243036655 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1455243036655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109360162202430831321 : Int) * (-1455243036655 : Int) * (34556598094950404253242359808000 : Int) = (-31829122906509759158833625014251 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (-31829122906509759158833625014251) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1591647732735 : Int) * (1079893690467200132913823744 : Int) = (269423823894828569433984375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.hi) = N3.frac (269423823894828569433984375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34556598094950404253242359808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-31829122906509759158833625014251 : Int) * 1079893690467200132913823744 + (269423823894828569433984375 : Int) * 34556598094950404253242359808000) * (34556598094950404253242359808000 : Int) = (-23207560541875244936946125014251 : Int) * 34556598094950404253242359808000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.hi)) = N3.frac (-23207560541875244936946125014251) (34556598094950404253242359808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-738411304205 : Int) * 172782990474752021266211799040000 ≤ (-116037802709649112537460486733897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65092919286360482817422737276928 rfl
  have hInt80 : (-116037802709649112537460486733897 : Int) * 1099511627776 < ((-738411304205 : Int)+1) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107690071188391538448789061763071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.lo))) = N3.frac (-738411304205) 1099511627776 := root129_rdn_cert (-738411304205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34556598094950404253242359808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-738411304202 : Int)-1) * 34556598094950404253242359808000 < (-23207560541875244936946125014251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3914061098432800435960465588223 rfl
  have hInt84 : (-23207560541875244936946125014251 : Int) * 1099511627776 ≤ (-738411304202 : Int) * 34556598094950404253242359808000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30642536996517603817281894219776 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.hi))) = N3.frac (-738411304202) 1099511627776 := root129_rup_cert (-738411304202 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P06.g.lo = N3.frac (-738411304205) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-738411304205 : Int) * 1099511627776 = (-738411304205 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.lo))) = q11EdgeS002G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P06.g.hi = N3.frac (-369205652101) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-738411304202 : Int) * 549755813888 = (-369205652101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P06AtanValue.hi))) = q11EdgeS002G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P06.l.lo = N3.frac (743780218895) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743780218895 : Int) * 2199023255552 = (743780218895 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.lo) = q11EdgeS002G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P06.l.hi = N3.frac (743780218897) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (743780218897 : Int) * 2199023255552 = (743780218897 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P06LogValue.hi) = q11EdgeS002G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P06.a.lo = N3.frac (1591647732733) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591647732733 : Int) * 1099511627776 = (1591647732733 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P06AtanValue.lo = q11EdgeS002G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P06.a.hi = N3.frac (1591647732735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1591647732735 : Int) * 1099511627776 = (1591647732735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P06AtanValue.hi = q11EdgeS002G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P06_exact : edge (q11EdgeS002G018082X - pinnedEdge 6) q11EdgeS002G018082Y = q11EdgeS002G018082P06 := by
  rw [q11EdgeS002G018082P06U_exact]
  exact q11EdgeS002G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
