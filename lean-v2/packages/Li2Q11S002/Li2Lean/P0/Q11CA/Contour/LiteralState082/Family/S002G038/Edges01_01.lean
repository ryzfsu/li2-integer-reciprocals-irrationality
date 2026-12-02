/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082P01U : Rat := ((1266898423935911791967 : Rat) / 630191500502833602500)
def q11EdgeS002G038082P01LogArgument : Rat := ((1622047083938115835790029868424881085729089 : Rat) / 397141327306012924672599131803128006250000)
def q11EdgeS002G038082P01AtanArgument : Rat := ((1266898423935911791967 : Rat) / 130443349262500000000)
theorem q11EdgeS002G038082P01U_exact : q11EdgeS002G038082X - pinnedEdge 1 = q11EdgeS002G038082P01U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (12 : Int) * 1260383001005667205000) * (630191500502833602500 : Int) = (1266898423935911791967 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 1) = N3.frac (1266898423935911791967) (630191500502833602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P01U = N3.frac (1266898423935911791967) (630191500502833602500) := rfl
  have hInt9 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1266898423935911791967 : Int) * 630191500502833602500 = (1266898423935911791967 : Int) * 630191500502833602500 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 1) = q11EdgeS002G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P01LogArgument_exact : q11EdgeS002G038082P01U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P01LogArgument := by
  have hBridge1 : q11EdgeS002G038082P01U = N3.frac (1266898423935911791967) (630191500502833602500) := rfl
  have hInt2 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266898423935911791967 : Int) * (1266898423935911791967 : Int) * (397141327306012924672599131803128006250000 : Int) = (1605031616571297276496123618424881085729089 : Int) * 630191500502833602500 * 630191500502833602500 := rfl
  have hBridge6 : (q11EdgeS002G038082P01U * q11EdgeS002G038082P01U) = N3.frac (1605031616571297276496123618424881085729089) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01U ^ 2) = (q11EdgeS002G038082P01U * q11EdgeS002G038082P01U) := pow_two q11EdgeS002G038082P01U
  have hBridge8 : (q11EdgeS002G038082P01U ^ 2) = N3.frac (1605031616571297276496123618424881085729089) (397141327306012924672599131803128006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1605031616571297276496123618424881085729089 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 397141327306012924672599131803128006250000) * (397141327306012924672599131803128006250000 : Int) = (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P01U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P01LogArgument = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := rfl
  have hInt23 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 = (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 := rfl
  have hBridge26 : ((q11EdgeS002G038082P01U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P01AtanArgument_exact : q11EdgeS002G038082P01U / q11EdgeS002G038082Y = q11EdgeS002G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P01U = N3.frac (1266898423935911791967) (630191500502833602500) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1266898423935911791967 : Int) * 252076600201133441 * (130443349262500000000 : Int) = (1266898423935911791967 : Int) * 630191500502833602500 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P01U / q11EdgeS002G038082Y) = N3.frac (1266898423935911791967) (130443349262500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P01AtanArgument = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hInt10 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1266898423935911791967 : Int) * 130443349262500000000 = (1266898423935911791967 : Int) * 130443349262500000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P01U / q11EdgeS002G038082Y) = q11EdgeS002G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P01LogK : Int := 2
def q11EdgeS002G038082P01LogDown : Rat := ((561342873105 : Rat) / 549755813888)
def q11EdgeS002G038082P01LogUp : Rat := ((1122685746211 : Rat) / 1099511627776)
def q11EdgeS002G038082P01LogY : Rat := ((11587059217 : Rat) / 1111098686993)
theorem q11EdgeS002G038082P01LogK_exact : logRed q11EdgeS002G038082P01LogArgument = q11EdgeS002G038082P01LogK := by
  have hBridge1 : q11EdgeS002G038082P01LogArgument = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := rfl
  have hInt2 : (397141327306012924672599131803128006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-192686806805855584552856957410581290146191 : Int) * 1622047083938115835790029868424881085729089 + (786992064545212640864246506691695748067301 : Int) * 397141327306012924672599131803128006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P01LogArgument.num = (1622047083938115835790029868424881085729089 : Int) ∧ q11EdgeS002G038082P01LogArgument.den = (397141327306012924672599131803128006250000 : Nat) := N3.canonical hInt2 (-192686806805855584552856957410581290146191) (786992064545212640864246506691695748067301) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1622047083938115835790029868424881085729089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1622047083938115835790029868424881085729089 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1622047083938115835790029868424881085729089 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397141327306012924672599131803128006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397141327306012924672599131803128006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397141327306012924672599131803128006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1622047083938115835790029868424881085729089 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P01LogArgument / pow2z (2 : Int)) = N3.frac (1622047083938115835790029868424881085729089) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1622047083938115835790029868424881085729089 : Int) * 3 ≤ (4 : Int) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1488119985081859287391496503575404842812733 rfl
  have hBridge42 : (q11EdgeS002G038082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt45 : (2 : Int) * 1588565309224051698690396527212512025000000 ≤ (1622047083938115835790029868424881085729089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1689010633366244109989296550849619207187267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1622047083938115835790029868424881085729089 : Int) - (Nat.log2 397141327306012924672599131803128006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G038082P01LogDown_exact : rdn (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK) = q11EdgeS002G038082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogArgument = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := rfl
  have hInt10 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1622047083938115835790029868424881085729089 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK) = N3.frac (1622047083938115835790029868424881085729089) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1588565309224051698690396527212512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1122685746210 : Int) * 1588565309224051698690396527212512025000000 ≤ (1622047083938115835790029868424881085729089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587969636092554669128473713501674893576064 rfl
  have hInt18 : (1622047083938115835790029868424881085729089 : Int) * 1099511627776 < ((1122685746210 : Int)+1) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000595673131497029561922813710837131423935 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK)) = N3.frac (1122685746210) 1099511627776 := root129_rdn_cert (1122685746210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P01LogDown = N3.frac (561342873105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122685746210 : Int) * 549755813888 = (561342873105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK)) = q11EdgeS002G038082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P01LogUp_exact : rup (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK) = q11EdgeS002G038082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogArgument = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := rfl
  have hInt10 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1622047083938115835790029868424881085729089 : Int) * 1 * (1588565309224051698690396527212512025000000 : Int) = (1622047083938115835790029868424881085729089 : Int) * 397141327306012924672599131803128006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK) = N3.frac (1622047083938115835790029868424881085729089) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1588565309224051698690396527212512025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1122685746211 : Int)-1) * 1588565309224051698690396527212512025000000 < (1622047083938115835790029868424881085729089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587969636092554669128473713501674893576063 rfl
  have hInt18 : (1622047083938115835790029868424881085729089 : Int) * 1099511627776 ≤ (1122685746211 : Int) * 1588565309224051698690396527212512025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000595673131497029561922813710837131423936 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK)) = N3.frac (1122685746211) 1099511627776 := root129_rup_cert (1122685746211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P01LogUp = N3.frac (1122685746211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1122685746211 : Int) * 1099511627776 = (1122685746211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P01LogArgument / pow2z q11EdgeS002G038082P01LogK)) = q11EdgeS002G038082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P01LogY_exact : logCoordinate q11EdgeS002G038082P01LogDown = q11EdgeS002G038082P01LogY := by
  have hBridge1 : q11EdgeS002G038082P01LogDown = N3.frac (561342873105) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((561342873105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (11587059217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P01LogDown - (1 : Rat)) = N3.frac (11587059217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((561342873105 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111098686993 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P01LogDown + (1 : Rat)) = N3.frac (1111098686993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11587059217 : Int) * 549755813888 * (1111098686993 : Int) = (11587059217 : Int) * 549755813888 * (1111098686993 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P01LogDown - (1 : Rat)) / (q11EdgeS002G038082P01LogDown + (1 : Rat))) = N3.frac (11587059217) (1111098686993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P01LogDown = ((q11EdgeS002G038082P01LogDown - (1 : Rat)) / (q11EdgeS002G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P01LogDown = N3.frac (11587059217) (1111098686993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt23 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11587059217 : Int) * 1111098686993 = (11587059217 : Int) * 1111098686993 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P01LogDown = q11EdgeS002G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P01LogH0 : Rat := ((9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332 : Rat) / 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785)
def q11EdgeS002G038082P01LogH1 : Rat := ((2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523 : Rat) / 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465)
def q11EdgeS002G038082P01LogH2 : Rat := ((1304015575452862631802205066590362239152750090744391353263607907015268559712 : Rat) / 6519571389532213834163453458674977296169731097870690408368985987851399543785)
def q11EdgeS002G038082P01LogH3 : Rat := ((150897647414917003760030799530465224432541049593519 : Rat) / 1056194185078508726617126042954891548175492794811893)
def q11EdgeS002G038082P01LogH4 : Rat := ((13581151554084938843080340 : Rat) / 122219488931519290150822851)
def q11EdgeS002G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P01LogP1 : Rat := ((134259941298264653089 : Rat) / 1234540292237568587382049)
def q11EdgeS002G038082P01LogP2 : Rat := ((18025731837413470541191018780301517241921 : Rat) / 1524089733158021250529763409747318251335487438401)
def q11EdgeS002G038082P01LogP3 : Rat := ((2420133698349392800627015593197033968499912133642919152943969 : Rat) / 1881550184569181481721054389227987675662260057105538357393646749740663649)
def q11EdgeS002G038082P01LogP4 : Rat := ((324927008274341612765188092141524729572100946606457686810014341199935646839770241 : Rat) / 2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801)
def q11EdgeS002G038082P01LogP5 : Rat := ((43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449 : Rat) / 2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249)
def q11EdgeS002G038082P01LogP6 : Rat := ((5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961 : Rat) / 3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201)
theorem q11EdgeS002G038082P01LogH6_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 6 0 = q11EdgeS002G038082P01LogH6 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P01LogH5_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 5 1 = q11EdgeS002G038082P01LogH5 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1234540292237568587382049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH6)) = q11EdgeS002G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 5 0 q11EdgeS002G038082P01LogH6 q11EdgeS002G038082P01LogH5 q11EdgeS002G038082P01LogH6_exact hBridge32
theorem q11EdgeS002G038082P01LogH4_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 4 2 = q11EdgeS002G038082P01LogH4 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH4 = N3.frac (13581151554084938843080340) (122219488931519290150822851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13579943214613254461202539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (1 : Int) * (13579943214613254461202539 : Int) = (134259941298264653089 : Int) * 1234540292237568587382049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH5) = N3.frac (134259941298264653089) (13579943214613254461202539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13579943214613254461202539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122219488931519290150822851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13579943214613254461202539 + (134259941298264653089 : Int) * 9) * (122219488931519290150822851 : Int) = (13581151554084938843080340 : Int) * 9 * 13579943214613254461202539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH5)) = N3.frac (13581151554084938843080340) (122219488931519290150822851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122219488931519290150822851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122219488931519290150822851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13581151554084938843080340 : Int) * 122219488931519290150822851 = (13581151554084938843080340 : Int) * 122219488931519290150822851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH5)) = q11EdgeS002G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 4 1 q11EdgeS002G038082P01LogH5 q11EdgeS002G038082P01LogH4 q11EdgeS002G038082P01LogH5_exact hBridge32
theorem q11EdgeS002G038082P01LogH3_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 3 3 = q11EdgeS002G038082P01LogH3 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH3 = N3.frac (150897647414917003760030799530465224432541049593519) (1056194185078508726617126042954891548175492794811893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH4 = N3.frac (13581151554084938843080340) (122219488931519290150822851) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122219488931519290150822851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150884883582644103802446577564984506882213256401699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (13581151554084938843080340 : Int) * (150884883582644103802446577564984506882213256401699 : Int) = (1823404610414279654888852211531078618256170260 : Int) * 1234540292237568587382049 * 122219488931519290150822851 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH4) = N3.frac (1823404610414279654888852211531078618256170260) (150884883582644103802446577564984506882213256401699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150884883582644103802446577564984506882213256401699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1056194185078508726617126042954891548175492794811893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150884883582644103802446577564984506882213256401699 + (1823404610414279654888852211531078618256170260 : Int) * 7) * (1056194185078508726617126042954891548175492794811893 : Int) = (150897647414917003760030799530465224432541049593519 : Int) * 7 * 150884883582644103802446577564984506882213256401699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH4)) = N3.frac (150897647414917003760030799530465224432541049593519) (1056194185078508726617126042954891548175492794811893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1056194185078508726617126042954891548175492794811893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1056194185078508726617126042954891548175492794811893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150897647414917003760030799530465224432541049593519 : Int) * 1056194185078508726617126042954891548175492794811893 = (150897647414917003760030799530465224432541049593519 : Int) * 1056194185078508726617126042954891548175492794811893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH4)) = q11EdgeS002G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 3 2 q11EdgeS002G038082P01LogH4 q11EdgeS002G038082P01LogH3 q11EdgeS002G038082P01LogH4_exact hBridge32
theorem q11EdgeS002G038082P01LogH2_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 2 4 = q11EdgeS002G038082P01LogH2 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH2 = N3.frac (1304015575452862631802205066590362239152750090744391353263607907015268559712) (6519571389532213834163453458674977296169731097870690408368985987851399543785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH3 = N3.frac (150897647414917003760030799530465224432541049593519) (1056194185078508726617126042954891548175492794811893) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1056194185078508726617126042954891548175492794811893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1303914277906442766832690691734995459233946219574138081673797197570279908757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (150897647414917003760030799530465224432541049593519 : Int) * (1303914277906442766832690691734995459233946219574138081673797197570279908757 : Int) = (20259509283972993902874971073355983760774234050654317962141888997730191 : Int) * 1234540292237568587382049 * 1056194185078508726617126042954891548175492794811893 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH3) = N3.frac (20259509283972993902874971073355983760774234050654317962141888997730191) (1303914277906442766832690691734995459233946219574138081673797197570279908757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1303914277906442766832690691734995459233946219574138081673797197570279908757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6519571389532213834163453458674977296169731097870690408368985987851399543785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1303914277906442766832690691734995459233946219574138081673797197570279908757 + (20259509283972993902874971073355983760774234050654317962141888997730191 : Int) * 5) * (6519571389532213834163453458674977296169731097870690408368985987851399543785 : Int) = (1304015575452862631802205066590362239152750090744391353263607907015268559712 : Int) * 5 * 1303914277906442766832690691734995459233946219574138081673797197570279908757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH3)) = N3.frac (1304015575452862631802205066590362239152750090744391353263607907015268559712) (6519571389532213834163453458674977296169731097870690408368985987851399543785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6519571389532213834163453458674977296169731097870690408368985987851399543785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6519571389532213834163453458674977296169731097870690408368985987851399543785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1304015575452862631802205066590362239152750090744391353263607907015268559712 : Int) * 6519571389532213834163453458674977296169731097870690408368985987851399543785 = (1304015575452862631802205066590362239152750090744391353263607907015268559712 : Int) * 6519571389532213834163453458674977296169731097870690408368985987851399543785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH3)) = q11EdgeS002G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 2 3 q11EdgeS002G038082P01LogH3 q11EdgeS002G038082P01LogH2 q11EdgeS002G038082P01LogH3_exact hBridge32
theorem q11EdgeS002G038082P01LogH1_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 1 5 = q11EdgeS002G038082P01LogH1 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH1 = N3.frac (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523) (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH2 = N3.frac (1304015575452862631802205066590362239152750090744391353263607907015268559712) (6519571389532213834163453458674977296169731097870690408368985987851399543785) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6519571389532213834163453458674977296169731097870690408368985987851399543785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (1304015575452862631802205066590362239152750090744391353263607907015268559712 : Int) * (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) = (175077054612324138461969552856779338449088654502826888266271311796624703280514543380668361750368 : Int) * 1234540292237568587382049 * 6519571389532213834163453458674977296169731097870690408368985987851399543785 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH2) = N3.frac (175077054612324138461969552856779338449088654502826888266271311796624703280514543380668361750368) (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 + (175077054612324138461969552856779338449088654502826888266271311796624703280514543380668361750368 : Int) * 3) * (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) = (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523 : Int) * 3 * 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH2)) = N3.frac (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523) (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523 : Int) * 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 = (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523 : Int) * 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH2)) = q11EdgeS002G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 1 4 q11EdgeS002G038082P01LogH2 q11EdgeS002G038082P01LogH1 q11EdgeS002G038082P01LogH2_exact hBridge32
theorem q11EdgeS002G038082P01LogH0_exact : hsum (q11EdgeS002G038082P01LogY ^ 2) 0 6 = q11EdgeS002G038082P01LogH0 := by
  have hBridge1 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt2 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge6 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge8 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P01LogH0 = N3.frac (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332) (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P01LogH1 = N3.frac (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523) (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465) := rfl
  have hInt19 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134259941298264653089 : Int) * (2683066266553542449332521892874347823556029352010570375256564748120812498362153704037409477061255523 : Int) * (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) = (360228319446832711796770621012718261187775885655268686990028480582299980870286157421797213404699336257820424770380260547 : Int) * 1234540292237568587382049 * 8048673568496790375582179769964473132652740790068202645104895430427047620976619568482086426098515465 := rfl
  have hBridge23 : ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH1) = N3.frac (360228319446832711796770621012718261187775885655268686990028480582299980870286157421797213404699336257820424770380260547) (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 + (360228319446832711796770621012718261187775885655268686990028480582299980870286157421797213404699336257820424770380260547 : Int) * 1) * (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) = (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332 : Int) * 1 * 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH1)) = N3.frac (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332) (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332 : Int) * 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 = (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332 : Int) * 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P01LogY ^ 2) * q11EdgeS002G038082P01LogH1)) = q11EdgeS002G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 0 5 q11EdgeS002G038082P01LogH1 q11EdgeS002G038082P01LogH0 q11EdgeS002G038082P01LogH1_exact hBridge32
theorem q11EdgeS002G038082P01LogP0_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P01LogP0 := by
  have hBridge1 : q11EdgeS002G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P01LogP1_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P01LogP1 := by
  have hBridge1 : q11EdgeS002G038082P01LogP1 = N3.frac (134259941298264653089) (1234540292237568587382049) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134259941298264653089 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP0 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134259941298264653089 : Int) * 1234540292237568587382049 = (134259941298264653089 : Int) * 1234540292237568587382049 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP0 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 0 q11EdgeS002G038082P01LogP0 q11EdgeS002G038082P01LogP1 q11EdgeS002G038082P01LogP0_exact hBridge19
theorem q11EdgeS002G038082P01LogP2_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P01LogP2 := by
  have hBridge1 : q11EdgeS002G038082P01LogP2 = N3.frac (18025731837413470541191018780301517241921) (1524089733158021250529763409747318251335487438401) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP1 = N3.frac (134259941298264653089) (1234540292237568587382049) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1524089733158021250529763409747318251335487438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134259941298264653089 : Int) * (134259941298264653089 : Int) * (1524089733158021250529763409747318251335487438401 : Int) = (18025731837413470541191018780301517241921 : Int) * 1234540292237568587382049 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP1 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (18025731837413470541191018780301517241921) (1524089733158021250529763409747318251335487438401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1524089733158021250529763409747318251335487438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1524089733158021250529763409747318251335487438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18025731837413470541191018780301517241921 : Int) * 1524089733158021250529763409747318251335487438401 = (18025731837413470541191018780301517241921 : Int) * 1524089733158021250529763409747318251335487438401 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP1 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 1 q11EdgeS002G038082P01LogP1 q11EdgeS002G038082P01LogP2 q11EdgeS002G038082P01LogP1_exact hBridge19
theorem q11EdgeS002G038082P01LogP3_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P01LogP3 := by
  have hBridge1 : q11EdgeS002G038082P01LogP3 = N3.frac (2420133698349392800627015593197033968499912133642919152943969) (1881550184569181481721054389227987675662260057105538357393646749740663649) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP2 = N3.frac (18025731837413470541191018780301517241921) (1524089733158021250529763409747318251335487438401) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (1524089733158021250529763409747318251335487438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1881550184569181481721054389227987675662260057105538357393646749740663649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18025731837413470541191018780301517241921 : Int) * (134259941298264653089 : Int) * (1881550184569181481721054389227987675662260057105538357393646749740663649 : Int) = (2420133698349392800627015593197033968499912133642919152943969 : Int) * 1524089733158021250529763409747318251335487438401 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP2 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (2420133698349392800627015593197033968499912133642919152943969) (1881550184569181481721054389227987675662260057105538357393646749740663649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1881550184569181481721054389227987675662260057105538357393646749740663649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1881550184569181481721054389227987675662260057105538357393646749740663649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2420133698349392800627015593197033968499912133642919152943969 : Int) * 1881550184569181481721054389227987675662260057105538357393646749740663649 = (2420133698349392800627015593197033968499912133642919152943969 : Int) * 1881550184569181481721054389227987675662260057105538357393646749740663649 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP2 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 2 q11EdgeS002G038082P01LogP2 q11EdgeS002G038082P01LogP3 q11EdgeS002G038082P01LogP2_exact hBridge19
theorem q11EdgeS002G038082P01LogP4_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P01LogP4 := by
  have hBridge1 : q11EdgeS002G038082P01LogP4 = N3.frac (324927008274341612765188092141524729572100946606457686810014341199935646839770241) (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP3 = N3.frac (2420133698349392800627015593197033968499912133642919152943969) (1881550184569181481721054389227987675662260057105538357393646749740663649) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (1881550184569181481721054389227987675662260057105538357393646749740663649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2420133698349392800627015593197033968499912133642919152943969 : Int) * (134259941298264653089 : Int) * (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 : Int) = (324927008274341612765188092141524729572100946606457686810014341199935646839770241 : Int) * 1881550184569181481721054389227987675662260057105538357393646749740663649 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP3 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (324927008274341612765188092141524729572100946606457686810014341199935646839770241) (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324927008274341612765188092141524729572100946606457686810014341199935646839770241 : Int) * 2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 = (324927008274341612765188092141524729572100946606457686810014341199935646839770241 : Int) * 2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP3 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 3 q11EdgeS002G038082P01LogP3 q11EdgeS002G038082P01LogP4 q11EdgeS002G038082P01LogP3_exact hBridge19
theorem q11EdgeS002G038082P01LogP5_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P01LogP5 := by
  have hBridge1 : q11EdgeS002G038082P01LogP5 = N3.frac (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449) (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP4 = N3.frac (324927008274341612765188092141524729572100946606457686810014341199935646839770241) (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324927008274341612765188092141524729572100946606457686810014341199935646839770241 : Int) * (134259941298264653089 : Int) * (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 : Int) = (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449 : Int) * 2322849514717688420081437163048909994993575985589668873046145867367113310527162934626864769436801 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP4 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449) (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449 : Int) * 2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 = (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449 : Int) * 2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP4 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 4 q11EdgeS002G038082P01LogP4 q11EdgeS002G038082P01LogP5 q11EdgeS002G038082P01LogP4_exact hBridge19
theorem q11EdgeS002G038082P01LogP6_exact : (q11EdgeS002G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P01LogP6 := by
  have hBridge1 : q11EdgeS002G038082P01LogP6 = N3.frac (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961) (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201) := rfl
  have hBridge2 : q11EdgeS002G038082P01LogP5 = N3.frac (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449) (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249) := rfl
  have hBridge3 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hInt4 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge8 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge10 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge9.trans hBridge8
  have hInt11 : (2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43624681057133858145892133776109274160816868894764387502572617422203567677618074704004671100330924449 : Int) * (134259941298264653089 : Int) * (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 : Int) = (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961 : Int) * 2867651318723469437604915375163440550459598981480531538364670556259992000359991905178395140176690689612332657668747385249 * 1234540292237568587382049 := rfl
  have hBridge15 : (q11EdgeS002G038082P01LogP5 * (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961) (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961 : Int) * 3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 = (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961 : Int) * 3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 := rfl
  have hBridge19 : (q11EdgeS002G038082P01LogP5 * (q11EdgeS002G038082P01LogY ^ 2)) = q11EdgeS002G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01LogY ^ 2) 5 q11EdgeS002G038082P01LogP5 q11EdgeS002G038082P01LogP6 q11EdgeS002G038082P01LogP5_exact hBridge19
def q11EdgeS002G038082P01LogPositive : QI := ⟨((1547180048787 : Rat) / 1099511627776), ((1547180048789 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P01LogPositive_exact : logPos q11EdgeS002G038082P01LogArgument q11EdgeS002G038082P01LogK = q11EdgeS002G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P01LogArgument q11EdgeS002G038082P01LogK q11EdgeS002G038082P01LogDown q11EdgeS002G038082P01LogUp q11EdgeS002G038082P01LogY q11EdgeS002G038082P01LogH0 q11EdgeS002G038082P01LogP6 q11EdgeS002G038082P01LogPositive
    q11EdgeS002G038082P01LogDown_exact q11EdgeS002G038082P01LogUp_exact q11EdgeS002G038082P01LogY_exact q11EdgeS002G038082P01LogH0_exact q11EdgeS002G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01LogDown = N3.frac (561342873105) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082P01LogUp = N3.frac (1122685746211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P01LogY = N3.frac (11587059217) (1111098686993) := rfl
  have hBridge7 : q11EdgeS002G038082P01LogH0 = N3.frac (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332) (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785) := rfl
  have hBridge8 : q11EdgeS002G038082P01LogP6 = N3.frac (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961) (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (561342873105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561342873104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111098686993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111098686992 rfl
  have hInt15 : (0 : Int) * 1111098686993 ≤ (11587059217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11587059217 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11587059217 : Int) * (9936772047696268434012828545562334225603698246715697049120573505921454581228242237600560957925637938842990479246980070148332 : Int) * (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) = (115137966142487010774834501295098749236815889158893857471592242986113194383467579399898283811902612279875555148401967641227536857776044 : Int) * 1111098686993 * 9936411819376821601301031774941321507342510470830041780433583477440872281247371951443139160712233239506732658822209689887785 := rfl
  have hBridge21 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0) = N3.frac (115137966142487010774834501295098749236815889158893857471592242986113194383467579399898283811902612279875555148401967641227536857776044) (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (115137966142487010774834501295098749236815889158893857471592242986113194383467579399898283811902612279875555148401967641227536857776044 : Int) * (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) = (230275932284974021549669002590197498473631778317787714943184485972226388766935158799796567623805224559751110296803935282455073715552088 : Int) * 1 * 11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) = N3.frac (230275932284974021549669002590197498473631778317787714943184485972226388766935158799796567623805224559751110296803935282455073715552088) (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3933546123586621704221354885815338043290133892103882628432309264256243898590822076282752828882830704130186778828399344140132998358068141209486216586751120593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11587059217 : Int) * (5857047117886309785394147261665192389529309583347436872752631850167011916850774289596148047080874581773944602879653472961 : Int) * (3933546123586621704221354885815338043290133892103882628432309264256243898590822076282752828882830704130186778828399344140132998358068141209486216586751120593 : Int) = (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 1111098686993 * 3540231097052320899647252604586030629988707840596884427167437967862899620513962837241972700435316519308634548376133384791558062611236842949995201 := rfl
  have hBridge31 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) = N3.frac (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537) (3933546123586621704221354885815338043290133892103882628432309264256243898590822076282752828882830704130186778828399344140132998358068141209486216586751120593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111098686993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11587059217 : Int) * (11587059217 : Int) * (1234540292237568587382049 : Int) = (134259941298264653089 : Int) * 1111098686993 * 1111098686993 := rfl
  have hBridge36 : (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) = N3.frac (134259941298264653089) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082P01LogY ^ 2) = (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogY) := pow_two q11EdgeS002G038082P01LogY
  have hBridge38 : (q11EdgeS002G038082P01LogY ^ 2) = N3.frac (134259941298264653089) (1234540292237568587382049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1234540292237568587382049 - (134259941298264653089 : Int) * 1) * (1234540292237568587382049 : Int) = (1234406032296270322728960 : Int) * 1 * 1234540292237568587382049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2)) = N3.frac (1234406032296270322728960) (1234540292237568587382049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3933546123586621704221354885815338043290133892103882628432309264256243898590822076282752828882830704130186778828399344140132998358068141209486216586751120593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1234540292237568587382049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3933118338705911526429486179661730204560449086227803252943702572480475467668384076009346338273838996392252072052585662420630949961603049610140919402300702720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1234406032296270322728960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 1234540292237568587382049 * (3933118338705911526429486179661730204560449086227803252943702572480475467668384076009346338273838996392252072052585662420630949961603049610140919402300702720 : Int) = (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 3933546123586621704221354885815338043290133892103882628432309264256243898590822076282752828882830704130186778828399344140132998358068141209486216586751120593 * (1234406032296270322728960 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))) = N3.frac (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537) (3933118338705911526429486179661730204560449086227803252943702572480475467668384076009346338273838996392252072052585662420630949961603049610140919402300702720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3933118338705911526429486179661730204560449086227803252943702572480475467668384076009346338273838996392252072052585662420630949961603049610140919402300702720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * (1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 : Int) = (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 1 * 3933118338705911526429486179661730204560449086227803252943702572480475467668384076009346338273838996392252072052585662420630949961603049610140919402300702720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2)))) = N3.frac (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537) (1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G038082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G038082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1122685746211 : Int) * 549755813888 - (561342873105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1122685746210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (561342873105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1122685746210 : Int) = (1 : Int) * 1099511627776 * (561342873105 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) / q11EdgeS002G038082P01LogDown) = N3.frac (1) (1122685746210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((230275932284974021549669002590197498473631778317787714943184485972226388766935158799796567623805224559751110296803935282455073715552088 : Int) * 1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 - (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505) * (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) = (150398941748793333301053082970543670260008105478766089777146261097679480509253450333887525761859649706444326929956120849382765688011468105590241628693618263 : Int) * 11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 * 1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) = N3.frac (150398941748793333301053082970543670260008105478766089777146261097679480509253450333887525761859649706444326929956120849382765688011468105590241628693618263) (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((150398941748793333301053082970543670260008105478766089777146261097679480509253450333887525761859649706444326929956120849382765688011468105590241628693618263 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320) * (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Int) = (967652816306914789805798092313689824461747724732093575928467386655739611150667943228265426520211922331845526565890128687946090988982596679907286394488200826895555119466663 : Int) * 7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogK : Rat) * L2.lo)) = N3.frac (967652816306914789805798092313689824461747724732093575928467386655739611150667943228265426520211922331845526565890128687946090988982596679907286394488200826895555119466663) (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((230275932284974021549669002590197498473631778317787714943184485972226388766935158799796567623805224559751110296803935282455073715552088 : Int) * 1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 + (67865951791707851356968546006132978245173840899372348129754039040485438420494601845851674436624997767164805021244093515638815331537 : Int) * 11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505) * (21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960 : Int) = (451196825246379999903160741962570428352754169744310404256960177117538227719419205590521467965224200000573589526705968298099174689744871686828068940018148603 : Int) * 11040334125931312756703176145673474606428534992871613649099086600026412227486563591480368072965542363128701552200829024261239623009080505 * 1966559169352955763214743089830865102280224543113901626471851286240237733834192038004673169136919498196126036026292831210315474980801524805070459701150351360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) = N3.frac (451196825246379999903160741962570428352754169744310404256960177117538227719419205590521467965224200000573589526705968298099174689744871686828068940018148603) (21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1122685746210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((451196825246379999903160741962570428352754169744310404256960177117538227719419205590521467965224200000573589526705968298099174689744871686828068940018148603 : Int) * 1122685746210 + (1 : Int) * 21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960) * (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) = (150398941755216071790997316030428906307636943229214600077096378869816825104097317182468500720491196923711812288395282727856143603312915627756606413488365993 : Int) * 21632150862882513395362173988139516125082469974252917891190364148642615072176112418051404860506114480157386396289221143313470224788816772855775056712653864960 * 1122685746210 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) / q11EdgeS002G038082P01LogDown)) = N3.frac (150398941755216071790997316030428906307636943229214600077096378869816825104097317182468500720491196923711812288395282727856143603312915627756606413488365993) (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((150398941755216071790997316030428906307636943229214600077096378869816825104097317182468500720491196923711812288395282727856143603312915627756606413488365993 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320) * (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Int) = (967652816307527309881058795111433963018342918634033748859821123954861400115477117093362095876883791816044582103950943691523479324480223456701911829489633777732739711186777 : Int) * 7210716954294171131787391329379838708360823324750972630396788049547538357392037472683801620168704826719128798763073714437823408262938924285258352237551288320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) / q11EdgeS002G038082P01LogDown)) + ((q11EdgeS002G038082P01LogK : Rat) * L2.hi)) = N3.frac (967652816307527309881058795111433963018342918634033748859821123954861400115477117093362095876883791816044582103950943691523479324480223456701911829489633777732739711186777) (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1547180048787 : Int) * 687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 ≤ (967652816306914789805798092313689824461747724732093575928467386655739611150667943228265426520211922331845526565890128687946090988982596679907286394488200826895555119466663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200973867058773273294780606724473003879565395772730991931697578721002458850360423442964558899814537626666150569487122569226629011460943548266629051537010143920780096831488 rfl
  have hInt114 : (967652816306914789805798092313689824461747724732093575928467386655739611150667943228265426520211922331845526565890128687946090988982596679907286394488200826895555119466663 : Int) * 1099511627776 < ((1547180048787 : Int)+1) * 687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486693689159771794662848723851454607315123718297300424999148449563789330909469810386896282867373041215413851143605081947930296977970335089167219542894989856079219903168511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogK : Rat) * L2.lo))) = N3.frac (1547180048787) 1099511627776 := root129_rdn_cert (1547180048787 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1547180048789 : Int)-1) * 687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 < (967652816307527309881058795111433963018342918634033748859821123954861400115477117093362095876883791816044582103950943691523479324480223456701911829489633777732739711186777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186779255835601566050566361273410140105464746022380780019335550402699406720766545563449659613352025039660375920972430001940523360412500597470409124620822535089296037117951 rfl
  have hInt118 : (967652816307527309881058795111433963018342918634033748859821123954861400115477117093362095876883791816044582103950943691523479324480223456701911829489633777732739711186777 : Int) * 1099511627776 ≤ (1547180048789 : Int) * 687667556218545067957629330575927611194689114070031416930846028284791789759830233829860841767187578842080001713092204517156925989431278637433848594432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500888300382943501907062969302517471089224368047650636911510477882092383039063688266411182153835553802419625792119774515216402629018778039963439469811177464910703962882048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) / q11EdgeS002G038082P01LogDown)) + ((q11EdgeS002G038082P01LogK : Rat) * L2.hi))) = N3.frac (1547180048789) 1099511627776 := root129_rup_cert (1547180048789 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082P01LogPositive.lo = N3.frac (1547180048787) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G038082P01LogPositive.hi = N3.frac (1547180048789) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1547180048787 : Int) * 1099511627776 = (1547180048787 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogK : Rat) * L2.lo))) = q11EdgeS002G038082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1547180048789 : Int) * 1099511627776 = (1547180048789 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082P01LogY * q11EdgeS002G038082P01LogP6) / ((1 : Rat) - (q11EdgeS002G038082P01LogY ^ 2))))) + ((q11EdgeS002G038082P01LogUp - q11EdgeS002G038082P01LogDown) / q11EdgeS002G038082P01LogDown)) + ((q11EdgeS002G038082P01LogK : Rat) * L2.hi))) = q11EdgeS002G038082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082P01LogValue : QI := ⟨((1547180048787 : Rat) / 1099511627776), ((1547180048789 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082P01LogValue_exact : logI q11EdgeS002G038082P01LogArgument = q11EdgeS002G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P01LogArgument q11EdgeS002G038082P01LogK q11EdgeS002G038082P01LogPositive q11EdgeS002G038082P01LogValue q11EdgeS002G038082P01LogK_exact q11EdgeS002G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01LogArgument = N3.frac (1622047083938115835790029868424881085729089) (397141327306012924672599131803128006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397141327306012924672599131803128006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397141327306012924672599131803128006249999 rfl
  have hInt7 : (0 : Int) * 397141327306012924672599131803128006250000 < (1622047083938115835790029868424881085729089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622047083938115835790029868424881085729088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P01LogPositive.lo = N3.frac (1547180048787) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P01LogPositive.hi = N3.frac (1547180048789) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082P01LogValue.lo = N3.frac (1547180048787) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P01LogValue.hi = N3.frac (1547180048789) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1547180048787 : Int) * 1099511627776 = (1547180048787 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P01LogPositive.lo = q11EdgeS002G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1547180048789 : Int) * 1099511627776 = (1547180048789 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082P01LogPositive.hi = q11EdgeS002G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P01AtanMagnitude : Rat := ((1266898423935911791967 : Rat) / 130443349262500000000)
def q11EdgeS002G038082P01AtanReduced : Rat := ((130443349262500000000 : Rat) / 1266898423935911791967)
def q11EdgeS002G038082P01AtanRatio : Rat := ((130443349262500000000 : Rat) / 1266898423935911791967)
def q11EdgeS002G038082P01AtanDown : Rat := ((113208743945 : Rat) / 1099511627776)
def q11EdgeS002G038082P01AtanUp : Rat := ((56604371973 : Rat) / 549755813888)
def q11EdgeS002G038082P01AtanIndex : Nat := 0
theorem q11EdgeS002G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P01AtanArgument = q11EdgeS002G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P01AtanArgument = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt5 : (0 : Int) * 130443349262500000000 ≤ (1266898423935911791967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266898423935911791967 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P01AtanMagnitude = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hInt8 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266898423935911791967 : Int) * 130443349262500000000 = (1266898423935911791967 : Int) * 130443349262500000000 := rfl
  have hBridge11 : q11EdgeS002G038082P01AtanArgument = q11EdgeS002G038082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P01AtanMagnitude = q11EdgeS002G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P01AtanMagnitude = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt5 : (1 : Int) * 130443349262500000000 < (1266898423935911791967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136455074673411791966 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (130443349262500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 130443349262500000000 * (1266898423935911791967 : Int) = (130443349262500000000 : Int) * 1 * (1266898423935911791967 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P01AtanMagnitude) = N3.frac (130443349262500000000) (1266898423935911791967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P01AtanReduced = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hInt14 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130443349262500000000 : Int) * 1266898423935911791967 = (130443349262500000000 : Int) * 1266898423935911791967 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P01AtanMagnitude) = q11EdgeS002G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P01AtanIndex_exact : atIdx q11EdgeS002G038082P01AtanReduced = q11EdgeS002G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P01AtanReduced = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1266898423935911791967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266898423935911791966 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (130443349262500000000 : Int) * 8 < (1 : Int) * 1266898423935911791967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223351629835911791966 rfl
  have hBridge13 : q11EdgeS002G038082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082P01AtanIndex]
theorem q11EdgeS002G038082P01AtanRatio_exact : (q11EdgeS002G038082P01AtanReduced - (q11EdgeS002G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P01AtanReduced * ((q11EdgeS002G038082P01AtanIndex : Rat) / 4)) = q11EdgeS002G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P01AtanReduced = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((130443349262500000000 : Int) * 1 - (0 : Int) * 1266898423935911791967) * (1266898423935911791967 : Int) = (130443349262500000000 : Int) * 1266898423935911791967 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082P01AtanReduced - ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (130443349262500000000) (1266898423935911791967) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130443349262500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1266898423935911791967 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082P01AtanReduced * ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P01AtanReduced * ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (130443349262500000000 : Int) * 1 * (1266898423935911791967 : Int) = (130443349262500000000 : Int) * 1266898423935911791967 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P01AtanReduced - ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P01AtanReduced * ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (130443349262500000000) (1266898423935911791967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P01AtanRatio = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hInt35 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1266898423935911791967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (130443349262500000000 : Int) * 1266898423935911791967 = (130443349262500000000 : Int) * 1266898423935911791967 := rfl
  have hBridge38 : ((q11EdgeS002G038082P01AtanReduced - ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P01AtanReduced * ((q11EdgeS002G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P01AtanDown_exact : rdn q11EdgeS002G038082P01AtanRatio = q11EdgeS002G038082P01AtanDown := by
  have hBridge1 : q11EdgeS002G038082P01AtanRatio = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hInt2 : 0 < (1266898423935911791967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113208743945 : Int) * 1266898423935911791967 ≤ (130443349262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479966968301789110185 rfl
  have hInt4 : (130443349262500000000 : Int) * 1099511627776 < ((113208743945 : Int)+1) * 1266898423935911791967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786931455634122681781 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P01AtanRatio) = N3.frac (113208743945) 1099511627776 := root129_rdn_cert (113208743945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113208743945 : Int) * 1099511627776 = (113208743945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P01AtanRatio) = q11EdgeS002G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P01AtanUp_exact : rup q11EdgeS002G038082P01AtanRatio = q11EdgeS002G038082P01AtanUp := by
  have hBridge1 : q11EdgeS002G038082P01AtanRatio = N3.frac (130443349262500000000) (1266898423935911791967) := rfl
  have hInt2 : 0 < (1266898423935911791967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113208743946 : Int)-1) * 1266898423935911791967 < (130443349262500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479966968301789110184 rfl
  have hInt4 : (130443349262500000000 : Int) * 1099511627776 ≤ (113208743946 : Int) * 1266898423935911791967 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 786931455634122681782 rfl
  have hBridge5 : (rup q11EdgeS002G038082P01AtanRatio) = N3.frac (113208743946) 1099511627776 := root129_rup_cert (113208743946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P01AtanUp = N3.frac (56604371973) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113208743946 : Int) * 549755813888 = (56604371973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P01AtanRatio) = q11EdgeS002G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P01AtanH0 : Rat := ((162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS002G038082P01AtanH1 : Rat := ((44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981 : Rat) / (63 * 2 ^ 320))
def q11EdgeS002G038082P01AtanH2 : Rat := ((110475363168354167957133332481448519102358013454999256107033760396533947263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G038082P01AtanH3 : Rat := ((13045998459568518119701111734820375612814400898109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G038082P01AtanH4 : Rat := ((1198439821673679977663701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P01AtanP1 : Rat := ((12816219705604574163025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082P01AtanP2 : Rat := ((164255487542326997627955284733847379277150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082P01AtanP3 : Rat := ((2105134416193657912456054437916602689364517835592638693616230640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082P01AtanP4 : Rat := ((26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082P01AtanP5 : Rat := ((345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082P01AtanP6 : Rat := ((4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082P01AtanH6_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 6 0 = q11EdgeS002G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P01AtanH5_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 5 1 = q11EdgeS002G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12816219705604574163025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH6)) = q11EdgeS002G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 5 0 q11EdgeS002G038082P01AtanH6 q11EdgeS002G038082P01AtanH5 q11EdgeS002G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb6b7920b3206750 : q11EdgeS002G038082P01AtanH4 = N3.frac (1198439821673679977663701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanH4_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 4 2 = q11EdgeS002G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH4 = N3.frac (1198439821673679977663701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb6b7920b3206750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12816219705604574163025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1165110882327688560275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH5) = N3.frac (-1165110882327688560275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1165110882327688560275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1198439821673679977663701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH5)) = N3.frac (1198439821673679977663701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1198439821673679977663701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1198439821673679977663701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH5)) = q11EdgeS002G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 4 1 q11EdgeS002G038082P01AtanH5 q11EdgeS002G038082P01AtanH4 q11EdgeS002G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9247e13d9e094428 : q11EdgeS002G038082P01AtanH3 = N3.frac (13045998459568518119701111734820375612814400898109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanH3_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 3 3 = q11EdgeS002G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH3 = N3.frac (13045998459568518119701111734820375612814400898109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9247e13d9e094428
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH4 = N3.frac (1198439821673679977663701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb6b7920b3206750
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12816219705604574163025 : Int) * (1198439821673679977663701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-15359468058515449161721679946595937726998855525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH4) = N3.frac (-15359468058515449161721679946595937726998855525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-15359468058515449161721679946595937726998855525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13045998459568518119701111734820375612814400898109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH4)) = N3.frac (13045998459568518119701111734820375612814400898109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13045998459568518119701111734820375612814400898109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13045998459568518119701111734820375612814400898109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH4)) = q11EdgeS002G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 3 2 q11EdgeS002G038082P01AtanH4 q11EdgeS002G038082P01AtanH3 q11EdgeS002G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db915517f0826b3b : q11EdgeS002G038082P01AtanH2 = N3.frac (110475363168354167957133332481448519102358013454999256107033760396533947263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanH2_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 2 4 = q11EdgeS002G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH2 = N3.frac (110475363168354167957133332481448519102358013454999256107033760396533947263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db915517f0826b3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH3 = N3.frac (13045998459568518119701111734820375612814400898109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9247e13d9e094428
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-12816219705604574163025 : Int) * (13045998459568518119701111734820375612814400898109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-167200382536808961322882013071069478954694409632947650925486056980219725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH3) = N3.frac (-167200382536808961322882013071069478954694409632947650925486056980219725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-167200382536808961322882013071069478954694409632947650925486056980219725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110475363168354167957133332481448519102358013454999256107033760396533947263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH3)) = N3.frac (110475363168354167957133332481448519102358013454999256107033760396533947263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110475363168354167957133332481448519102358013454999256107033760396533947263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110475363168354167957133332481448519102358013454999256107033760396533947263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH3)) = q11EdgeS002G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 2 3 q11EdgeS002G038082P01AtanH3 q11EdgeS002G038082P01AtanH2 q11EdgeS002G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9bef8faabeef867b : q11EdgeS002G038082P01AtanH1 = N3.frac (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanH1_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 1 5 = q11EdgeS002G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH1 = N3.frac (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9bef8faabeef867b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH2 = N3.frac (110475363168354167957133332481448519102358013454999256107033760396533947263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db915517f0826b3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-12816219705604574163025 : Int) * (110475363168354167957133332481448519102358013454999256107033760396533947263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-283175305284416494002696488864102243205202093756510083433553106571442908824128864138505542910115 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH2) = N3.frac (-283175305284416494002696488864102243205202093756510083433553106571442908824128864138505542910115) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-283175305284416494002696488864102243205202093756510083433553106571442908824128864138505542910115 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH2)) = N3.frac (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH2)) = q11EdgeS002G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 1 4 q11EdgeS002G038082P01AtanH2 q11EdgeS002G038082P01AtanH1 q11EdgeS002G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab6ead057dda5539 : q11EdgeS002G038082P01AtanH0 = N3.frac (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanH0_exact : hsum (-q11EdgeS002G038082P01AtanDown ^ 2) 0 6 = q11EdgeS002G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge8 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (-12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P01AtanH0 = N3.frac (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab6ead057dda5539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P01AtanH1 = N3.frac (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9bef8faabeef867b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-12816219705604574163025 : Int) * (44572552449054695236292759340696492163451592875733198085454320657695171332569322686343698282757981 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-571251625026668207300920049735985340871875717997881647883417389356261493054322087425193712519944883824997141151713852525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH1) = N3.frac (-571251625026668207300920049735985340871875717997881647883417389356261493054322087425193712519944883824997141151713852525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-571251625026668207300920049735985340871875717997881647883417389356261493054322087425193712519944883824997141151713852525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH1)) = N3.frac (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P01AtanDown ^ 2)) * q11EdgeS002G038082P01AtanH1)) = q11EdgeS002G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P01AtanDown ^ 2) 0 5 q11EdgeS002G038082P01AtanH1 q11EdgeS002G038082P01AtanH0 q11EdgeS002G038082P01AtanH1_exact hBridge33
theorem q11EdgeS002G038082P01AtanP0_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81ff1b1273644a09 : q11EdgeS002G038082P01AtanP1 = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP1_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP1 = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81ff1b1273644a09
  have hBridge2 : q11EdgeS002G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP0 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12816219705604574163025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12816219705604574163025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP0 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 0 q11EdgeS002G038082P01AtanP0 q11EdgeS002G038082P01AtanP1 q11EdgeS002G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8892cafa79cdba68 : q11EdgeS002G038082P01AtanP2 = N3.frac (164255487542326997627955284733847379277150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP2_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP2 = N3.frac (164255487542326997627955284733847379277150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8892cafa79cdba68
  have hBridge2 : q11EdgeS002G038082P01AtanP1 = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81ff1b1273644a09
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12816219705604574163025 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (164255487542326997627955284733847379277150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP1 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (164255487542326997627955284733847379277150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164255487542326997627955284733847379277150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (164255487542326997627955284733847379277150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP1 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 1 q11EdgeS002G038082P01AtanP1 q11EdgeS002G038082P01AtanP2 q11EdgeS002G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_862878e80b5009ad : q11EdgeS002G038082P01AtanP3 = N3.frac (2105134416193657912456054437916602689364517835592638693616230640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP3_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP3 = N3.frac (2105134416193657912456054437916602689364517835592638693616230640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_862878e80b5009ad
  have hBridge2 : q11EdgeS002G038082P01AtanP2 = N3.frac (164255487542326997627955284733847379277150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8892cafa79cdba68
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164255487542326997627955284733847379277150625 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2105134416193657912456054437916602689364517835592638693616230640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP2 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (2105134416193657912456054437916602689364517835592638693616230640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2105134416193657912456054437916602689364517835592638693616230640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2105134416193657912456054437916602689364517835592638693616230640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP2 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 2 q11EdgeS002G038082P01AtanP2 q11EdgeS002G038082P01AtanP3 q11EdgeS002G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d68fc6850682171d : q11EdgeS002G038082P01AtanP4 = N3.frac (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP4_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP4 = N3.frac (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d68fc6850682171d
  have hBridge2 : q11EdgeS002G038082P01AtanP3 = N3.frac (2105134416193657912456054437916602689364517835592638693616230640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_862878e80b5009ad
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2105134416193657912456054437916602689364517835592638693616230640625 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP3 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP3 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 3 q11EdgeS002G038082P01AtanP3 q11EdgeS002G038082P01AtanP4 q11EdgeS002G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc2fcc06f59af771 : q11EdgeS002G038082P01AtanP5 = N3.frac (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP5_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP5 = N3.frac (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2fcc06f59af771
  have hBridge2 : q11EdgeS002G038082P01AtanP4 = N3.frac (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d68fc6850682171d
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26979865187767539511373852572515750367986794308020343817655896937247160565736218937890625 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP4 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP4 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 4 q11EdgeS002G038082P01AtanP4 q11EdgeS002G038082P01AtanP5 q11EdgeS002G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62e6bc565b2bf61b : q11EdgeS002G038082P01AtanP6 = N3.frac (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanP6_exact : (q11EdgeS002G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P01AtanP6 = N3.frac (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62e6bc565b2bf61b
  have hBridge2 : q11EdgeS002G038082P01AtanP5 = N3.frac (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc2fcc06f59af771
  have hBridge3 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113208743945 : Int) * (113208743945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12816219705604574163025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P01AtanDown ^ 2) = (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanDown) := pow_two q11EdgeS002G038082P01AtanDown
  have hBridge10 : (q11EdgeS002G038082P01AtanDown ^ 2) = N3.frac (12816219705604574163025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345779879874021194259457535629993765675951807287587621899740666644828254806179340030575759317069004068369140625 : Int) * (12816219705604574163025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P01AtanP5 * (q11EdgeS002G038082P01AtanDown ^ 2)) = N3.frac (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P01AtanP5 * (q11EdgeS002G038082P01AtanDown ^ 2)) = q11EdgeS002G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P01AtanDown ^ 2) 5 q11EdgeS002G038082P01AtanP5 q11EdgeS002G038082P01AtanP6 q11EdgeS002G038082P01AtanP5_exact hBridge19
def q11EdgeS002G038082P01AtanSeries : QI := ⟨((288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Rat) / (819 * 2 ^ 520)), ((288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS002G038082P01AtanShifted : QI := ⟨((288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Rat) / (819 * 2 ^ 520)), ((288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS002G038082P01AtanPositive : QI := ⟨((393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Rat) / (78105926513671875 * 2 ^ 520)), ((393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G038082P01AtanValue : QI := ⟨((1614297611039 : Rat) / 1099511627776), ((1614297611041 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b63ff9b01d257570 : q11EdgeS002G038082P01AtanSeries.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9989b1ddac561abf : q11EdgeS002G038082P01AtanSeries.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanSeries_exact : atser q11EdgeS002G038082P01AtanRatio = q11EdgeS002G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P01AtanRatio q11EdgeS002G038082P01AtanDown q11EdgeS002G038082P01AtanUp q11EdgeS002G038082P01AtanH0 q11EdgeS002G038082P01AtanP6 q11EdgeS002G038082P01AtanSeries
    q11EdgeS002G038082P01AtanDown_exact q11EdgeS002G038082P01AtanUp_exact q11EdgeS002G038082P01AtanH0_exact q11EdgeS002G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01AtanDown = N3.frac (113208743945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P01AtanUp = N3.frac (56604371973) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082P01AtanH0 = N3.frac (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab6ead057dda5539
  have hBridge7 : q11EdgeS002G038082P01AtanP6 = N3.frac (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62e6bc565b2bf61b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113208743945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113208743945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (113208743945 : Int) * (162110490694448572941021987786453762741899589230243199660448122072704538694006673174242463544128738496636902693131378230163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (18352325031826133727050813801931561365829491720067282040437182395684910794649146169504115424713267564581631360624591108303470342613035 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) = N3.frac (18352325031826133727050813801931561365829491720067282040437182395684910794649146169504115424713267564581631360624591108303470342613035) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113208743945 : Int) * (4431590910243012928921413956712388162977318794159049618966675248224669989589069190558077657151789330383728586022845608695097900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) = N3.frac (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat)) = N3.frac (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((18352325031826133727050813801931561365829491720067282040437182395684910794649146169504115424713267564581631360624591108303470342613035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) - ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat))) = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((18352325031826133727050813801931561365829491720067282040437182395684910794649146169504115424713267564581631360624591108303470342613035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (501694840626690728395588837652802065551948212210588009918148153664235980683514749764777825139922416301994538089437234435031003782029381103515625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (288425794552179900982739332364698192377773224631236412320953320127489009062555957743466230395997979482140477792103721966505638785244759130740669143536025338455 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) + ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat))) = N3.frac (288425794552179900982739332364698192377773224631236412320953320127489009062555957743466230395997979482140477792103721966505638785244759130740669143536025338455) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56604371973 : Int) * 1099511627776 - (113208743945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082P01AtanUp - q11EdgeS002G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((288425794552179900982739332364698192377773224631236412320953320127489009062555957743466230395997979482140477792103721966505638785244759130740669143536025338455 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) + ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P01AtanUp - q11EdgeS002G038082P01AtanDown)) = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082P01AtanSeries.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63ff9b01d257570
  have hBridge52 : q11EdgeS002G038082P01AtanSeries.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9989b1ddac561abf
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) - ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat))) = q11EdgeS002G038082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanH0) + ((q11EdgeS002G038082P01AtanDown * q11EdgeS002G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P01AtanUp - q11EdgeS002G038082P01AtanDown)) = q11EdgeS002G038082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a23cee1ec4c0707 : q11EdgeS002G038082P01AtanShifted.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef06b9688de613db : q11EdgeS002G038082P01AtanShifted.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanShifted_exact : atanS q11EdgeS002G038082P01AtanReduced = q11EdgeS002G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P01AtanReduced q11EdgeS002G038082P01AtanRatio q11EdgeS002G038082P01AtanIndex q11EdgeS002G038082P01AtanSeries q11EdgeS002G038082P01AtanShifted
    q11EdgeS002G038082P01AtanIndex_exact q11EdgeS002G038082P01AtanRatio_exact q11EdgeS002G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01AtanSeries.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63ff9b01d257570
  have hBridge5 : q11EdgeS002G038082P01AtanSeries.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9989b1ddac561abf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082P01AtanSeries.lo) = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082P01AtanSeries.hi) = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082P01AtanShifted.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a23cee1ec4c0707
  have hBridge17 : q11EdgeS002G038082P01AtanShifted.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef06b9688de613db
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082P01AtanSeries.lo) = q11EdgeS002G038082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082P01AtanSeries.hi) = q11EdgeS002G038082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_132037837f890aab : q11EdgeS002G038082P01AtanPositive.lo = N3.frac (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc20c10540dfc553 : q11EdgeS002G038082P01AtanPositive.hi = N3.frac (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P01AtanPositive_exact : atanP q11EdgeS002G038082P01AtanMagnitude = q11EdgeS002G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P01AtanMagnitude q11EdgeS002G038082P01AtanReduced q11EdgeS002G038082P01AtanShifted q11EdgeS002G038082P01AtanPositive
    q11EdgeS002G038082P01AtanReduced_exact q11EdgeS002G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01AtanMagnitude = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt7 : (1 : Int) * 130443349262500000000 < (1266898423935911791967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136455074673411791966 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P01AtanShifted.lo = N3.frac (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a23cee1ec4c0707
  have hBridge24 : q11EdgeS002G038082P01AtanShifted.hi = N3.frac (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef06b9688de613db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (288425794554736613045448130002199720508973827835644514199795931500042658612489137197559618438876510180549477716483620223094070809396131022822006249201876992599 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P01AtanShifted.hi) = N3.frac (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (288425794552116687432820369332920348184228971570976866846214786038239322395194264009900107537527617476172847567649670654706369693705945224264133441516982369705 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P01AtanShifted.lo) = N3.frac (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P01AtanPositive.lo = N3.frac (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_132037837f890aab
  have hBridge46 : q11EdgeS002G038082P01AtanPositive.hi = N3.frac (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc20c10540dfc553
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P01AtanShifted.hi) = q11EdgeS002G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P01AtanShifted.lo) = q11EdgeS002G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P01AtanValue_exact : atanI q11EdgeS002G038082P01AtanArgument = q11EdgeS002G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P01AtanArgument q11EdgeS002G038082P01AtanMagnitude q11EdgeS002G038082P01AtanPositive q11EdgeS002G038082P01AtanValue
    q11EdgeS002G038082P01AtanMagnitude_exact q11EdgeS002G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01AtanArgument = N3.frac (1266898423935911791967) (130443349262500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (130443349262500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130443349262499999999 rfl
  have hInt7 : (0 : Int) * 130443349262500000000 ≤ (1266898423935911791967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266898423935911791967 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P01AtanPositive.lo = N3.frac (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_132037837f890aab
  have hBridge10 : q11EdgeS002G038082P01AtanPositive.hi = N3.frac (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc20c10540dfc553
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1614297611039 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217526856432392895602714451552851136535697451967088531372032248554412825566316080858489376633496527254555250442041981584603700844870355696110972865754492363646613522703450112 rfl
  have hInt13 : (393609445090053604422367630645066861058562554258961053228635989409755907625678451980229181615682710707915419007333666976534810853060381127237462311408958785506237085395374937 : Int) * 1099511627776 < ((1614297611039 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50563834354301123551365784617329234030845531603838474886649314492660532359226765186450443927995023216102368988005188231051192466237657994956633543815402036353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P01AtanPositive.lo) = N3.frac (1614297611039) 1099511627776 := root129_rdn_cert (1614297611039 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1614297611041 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224155279038219712696014061870569421345096424504744619444648082249765887990737156530810634026965639045903026076479110601085479166987373683922905443873681936898041201645584383 rfl
  have hInt17 : (393609445090303460000473884638902004692993468007777238222946398406227956770712291885046944998532937441227794172613844833905541759858194815075909889659301579075825300548693159 : Int) * 1099511627776 ≤ (1614297611041 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43935411748474306458066174299610949221446559066182386814033480797307469934805689514129186534525911424754593353568059214569414144120640007144700965696212463101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G038082P01AtanPositive.hi) = N3.frac (1614297611041) 1099511627776 := root129_rup_cert (1614297611041 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P01AtanValue.lo = N3.frac (1614297611039) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G038082P01AtanValue.hi = N3.frac (1614297611041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614297611039 : Int) * 1099511627776 = (1614297611039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P01AtanPositive.lo) = q11EdgeS002G038082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614297611041 : Int) * 1099511627776 = (1614297611041 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P01AtanPositive.hi) = q11EdgeS002G038082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P01 : EV := ⟨⟨((-321069354951 : Rat) / 1099511627776), ((-321069354947 : Rat) / 1099511627776)⟩, ⟨((1547180048787 : Rat) / 2199023255552), ((1547180048789 : Rat) / 2199023255552)⟩, ⟨((1614297611039 : Rat) / 1099511627776), ((1614297611041 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G038082P01AtU_exact : edge q11EdgeS002G038082P01U q11EdgeS002G038082Y = q11EdgeS002G038082P01 := by
  refine q11Edge082_exact q11EdgeS002G038082P01U q11EdgeS002G038082Y q11EdgeS002G038082P01LogArgument q11EdgeS002G038082P01AtanArgument q11EdgeS002G038082P01LogValue q11EdgeS002G038082P01AtanValue q11EdgeS002G038082P01
    q11EdgeS002G038082P01LogArgument_exact q11EdgeS002G038082P01AtanArgument_exact q11EdgeS002G038082P01LogValue_exact q11EdgeS002G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P01U = N3.frac (1266898423935911791967) (630191500502833602500) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (630191500502833602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630191500502833602499 rfl
  have hInt18 : (0 : Int) * 630191500502833602500 ≤ (1266898423935911791967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1266898423935911791967 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P01LogValue.lo = N3.frac (1547180048787) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P01LogValue.hi = N3.frac (1547180048789) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1547180048787 : Int) * (2199023255552 : Int) = (1547180048787 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) = N3.frac (1547180048787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1547180048789 : Int) * (2199023255552 : Int) = (1547180048789 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) = N3.frac (1547180048789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P01AtanValue.lo = N3.frac (1614297611039) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G038082P01AtanValue.hi = N3.frac (1614297611041) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1547180048787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651843206765 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-651843206765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277161153011388198714098057216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1266898423935911791967 : Int) * (-651843206765 : Int) * (277161153011388198714098057216000 : Int) = (-165163826260781835063989369411351 : Int) * 630191500502833602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (-165163826260781835063989369411351) (277161153011388198714098057216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (1614297611039 : Int) * (4330643015802940604907782144 : Int) = (1316089919314872828179609375 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.lo) = N3.frac (1316089919314872828179609375) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277161153011388198714098057216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277161153011388198714098057216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165163826260781835063989369411351 : Int) * 4330643015802940604907782144 + (1316089919314872828179609375 : Int) * 277161153011388198714098057216000) * (277161153011388198714098057216000 : Int) = (-80934071424629974060494369411351 : Int) * 277161153011388198714098057216000 * 4330643015802940604907782144 := rfl
  have hBridge57 : ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.lo)) = N3.frac (-80934071424629974060494369411351) (277161153011388198714098057216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1547180048789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-651843206763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-651843206763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630191500502833602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1266898423935911791967 : Int) * (-651843206763 : Int) * (1385805765056940993570490286080000 : Int) = (-825819131301375378472075023472821 : Int) * 630191500502833602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (-825819131301375378472075023472821) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (1614297611041 : Int) * (4330643015802940604907782144 : Int) = (1316089919316503370045390625 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.hi) = N3.frac (1316089919316503370045390625) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-825819131301375378472075023472821 : Int) * 4330643015802940604907782144 + (1316089919316503370045390625 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (-404670357120094300057550023472821 : Int) * 1385805765056940993570490286080000 * 4330643015802940604907782144 := rfl
  have hBridge77 : ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.hi)) = N3.frac (-404670357120094300057550023472821) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277161153011388198714098057216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-321069354951 : Int) * 277161153011388198714098057216000 ≤ (-80934071424629974060494369411351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207870040454450493346209935130624 rfl
  have hInt80 : (-80934071424629974060494369411351 : Int) * 1099511627776 < ((-321069354951 : Int)+1) * 277161153011388198714098057216000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69291112556937705367888122085375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.lo))) = N3.frac (-321069354951) 1099511627776 := root129_rdn_cert (-321069354951 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-321069354947 : Int)-1) * 1385805765056940993570490286080000 < (-404670357120094300057550023472821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241567920879334732657157319163903 rfl
  have hInt84 : (-404670357120094300057550023472821 : Int) * 1099511627776 ≤ (-321069354947 : Int) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1144237844177606260913332966916096 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.hi))) = N3.frac (-321069354947) 1099511627776 := root129_rup_cert (-321069354947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P01.g.lo = N3.frac (-321069354951) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-321069354951 : Int) * 1099511627776 = (-321069354951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.lo))) = q11EdgeS002G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P01.g.hi = N3.frac (-321069354947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-321069354947 : Int) * 1099511627776 = (-321069354947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P01AtanValue.hi))) = q11EdgeS002G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P01.l.lo = N3.frac (1547180048787) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547180048787 : Int) * 2199023255552 = (1547180048787 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.lo) = q11EdgeS002G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P01.l.hi = N3.frac (1547180048789) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1547180048789 : Int) * 2199023255552 = (1547180048789 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P01LogValue.hi) = q11EdgeS002G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P01.a.lo = N3.frac (1614297611039) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614297611039 : Int) * 1099511627776 = (1614297611039 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G038082P01AtanValue.lo = q11EdgeS002G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P01.a.hi = N3.frac (1614297611041) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614297611041 : Int) * 1099511627776 = (1614297611041 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G038082P01AtanValue.hi = q11EdgeS002G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P01_exact : edge (q11EdgeS002G038082X - pinnedEdge 1) q11EdgeS002G038082Y = q11EdgeS002G038082P01 := by
  rw [q11EdgeS002G038082P01U_exact]
  exact q11EdgeS002G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
