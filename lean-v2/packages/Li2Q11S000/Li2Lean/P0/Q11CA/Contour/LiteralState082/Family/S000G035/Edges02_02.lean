/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082P02U : Rat := ((95295886057525023629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082P02LogArgument : Rat := ((9091030286272322150127108931517008329641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082P02AtanArgument : Rat := ((95295886057525023629 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082P02U_exact : q11EdgeS000G035082X - pinnedEdge 2 = q11EdgeS000G035082P02U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (16 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (95295886057525023629 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 2) = N3.frac (95295886057525023629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P02U = N3.frac (95295886057525023629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95295886057525023629 : Int) * 50037086961665605000 = (95295886057525023629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 2) = q11EdgeS000G035082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P02LogArgument_exact : q11EdgeS000G035082P02U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P02LogArgument := by
  have hBridge1 : q11EdgeS000G035082P02U = N3.frac (95295886057525023629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95295886057525023629 : Int) * (95295886057525023629 : Int) * (2503710071609286086054795840016025000000 : Int) = (9081305899488792191102108931517008329641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082P02U * q11EdgeS000G035082P02U) = N3.frac (9081305899488792191102108931517008329641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02U ^ 2) = (q11EdgeS000G035082P02U * q11EdgeS000G035082P02U) := pow_two q11EdgeS000G035082P02U
  have hBridge8 : (q11EdgeS000G035082P02U ^ 2) = N3.frac (9081305899488792191102108931517008329641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9081305899488792191102108931517008329641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P02U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P02LogArgument = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 = (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P02U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P02AtanArgument_exact : q11EdgeS000G035082P02U / q11EdgeS000G035082Y = q11EdgeS000G035082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P02U = N3.frac (95295886057525023629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95295886057525023629 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (95295886057525023629 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P02U / q11EdgeS000G035082Y) = N3.frac (95295886057525023629) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P02AtanArgument = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95295886057525023629 : Int) * 3118394905000000000 = (95295886057525023629 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P02U / q11EdgeS000G035082Y) = q11EdgeS000G035082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P02LogK : Int := 2
def q11EdgeS000G035082P02LogDown : Rat := ((249522039851 : Rat) / 274877906944)
def q11EdgeS000G035082P02LogUp : Rat := ((998088159405 : Rat) / 1099511627776)
def q11EdgeS000G035082P02LogY : Rat := ((-25355867093 : Rat) / 524399946795)
theorem q11EdgeS000G035082P02LogK_exact : logRed q11EdgeS000G035082P02LogArgument = q11EdgeS000G035082P02LogK := by
  have hBridge1 : q11EdgeS000G035082P02LogArgument = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (345393208736977244158432624993926615961 : Int) * 9091030286272322150127108931517008329641 + (-1254130882367854508367045237102678283852 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P02LogArgument.num = (9091030286272322150127108931517008329641 : Int) ∧ q11EdgeS000G035082P02LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (345393208736977244158432624993926615961) (-1254130882367854508367045237102678283852) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9091030286272322150127108931517008329641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9091030286272322150127108931517008329641 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9091030286272322150127108931517008329641 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9091030286272322150127108931517008329641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P02LogArgument / pow2z (2 : Int)) = N3.frac (9091030286272322150127108931517008329641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10014840286437144344219183360064100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10014840286437144344219183360064099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9091030286272322150127108931517008329641 : Int) * 3 ≤ (4 : Int) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12786270286931610926495406645705375011077 rfl
  have hBridge42 : (q11EdgeS000G035082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10014840286437144344219183360064100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10014840286437144344219183360064099999999 rfl
  have hInt45 : (2 : Int) * 10014840286437144344219183360064100000000 ≤ (9091030286272322150127108931517008329641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7243410285942677761942960074422824988923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9091030286272322150127108931517008329641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G035082P02LogDown_exact : rdn (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK) = q11EdgeS000G035082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogArgument = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9091030286272322150127108931517008329641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK) = N3.frac (9091030286272322150127108931517008329641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998088159404 : Int) * 10014840286437144344219183360064100000000 ≤ (9091030286272322150127108931517008329641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5118651042124459202772169095530299708416 rfl
  have hInt18 : (9091030286272322150127108931517008329641 : Int) * 1099511627776 < ((998088159404 : Int)+1) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4896189244312685141447014264533800291583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK)) = N3.frac (998088159404) 1099511627776 := root129_rdn_cert (998088159404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P02LogDown = N3.frac (249522039851) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998088159404 : Int) * 274877906944 = (249522039851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK)) = q11EdgeS000G035082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P02LogUp_exact : rup (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK) = q11EdgeS000G035082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogArgument = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9091030286272322150127108931517008329641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (9091030286272322150127108931517008329641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK) = N3.frac (9091030286272322150127108931517008329641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998088159405 : Int)-1) * 10014840286437144344219183360064100000000 < (9091030286272322150127108931517008329641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5118651042124459202772169095530299708415 rfl
  have hInt18 : (9091030286272322150127108931517008329641 : Int) * 1099511627776 ≤ (998088159405 : Int) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4896189244312685141447014264533800291584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK)) = N3.frac (998088159405) 1099511627776 := root129_rup_cert (998088159405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P02LogUp = N3.frac (998088159405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998088159405 : Int) * 1099511627776 = (998088159405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P02LogArgument / pow2z q11EdgeS000G035082P02LogK)) = q11EdgeS000G035082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P02LogY_exact : logCoordinate q11EdgeS000G035082P02LogDown = q11EdgeS000G035082P02LogY := by
  have hBridge1 : q11EdgeS000G035082P02LogDown = N3.frac (249522039851) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249522039851 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25355867093 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P02LogDown - (1 : Rat)) = N3.frac (-25355867093) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249522039851 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524399946795 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P02LogDown + (1 : Rat)) = N3.frac (524399946795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25355867093 : Int) * 274877906944 * (524399946795 : Int) = (-25355867093 : Int) * 274877906944 * (524399946795 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P02LogDown - (1 : Rat)) / (q11EdgeS000G035082P02LogDown + (1 : Rat))) = N3.frac (-25355867093) (524399946795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P02LogDown = ((q11EdgeS000G035082P02LogDown - (1 : Rat)) / (q11EdgeS000G035082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P02LogDown = N3.frac (-25355867093) (524399946795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt23 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25355867093 : Int) * 524399946795 = (-25355867093 : Int) * 524399946795 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P02LogDown = q11EdgeS000G035082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P02LogH0 : Rat := ((121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068 : Rat) / 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125)
def q11EdgeS000G035082P02LogH1 : Rat := ((146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607 : Rat) / 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125)
def q11EdgeS000G035082P02LogH2 : Rat := ((320791253898993044348495736776248487263903443948605339095462654774655968 : Rat) / 1601277343685150715873112841651546337983055473764615283433218896308703125)
def q11EdgeS000G035082P02LogH3 : Rat := ((833362106117062179140611878117120449807581459207 : Rat) / 5822926134508552894735420873841587652429240248125)
def q11EdgeS000G035082P02LogH4 : Rat := ((336748291794325340103124 : Rat) / 3024948346184587138492275)
def q11EdgeS000G035082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P02LogP1 : Rat := ((642919996037880270649 : Rat) / 274995304198598830772025)
def q11EdgeS000G035082P02LogP2 : Rat := ((413346121305347982909702909712441490881201 : Rat) / 75622417331279907723836634725215424057522600625)
def q11EdgeS000G035082P02LogP3 : Rat := ((265748486671907502897675229837257017215665877832352959386169449 : Rat) / 20795809658248710595754712229240861532247473685254743940691154497515625)
def q11EdgeS000G035082P02LogP4 : Rat := ((170855015998175449675037372651126051618406413349216729174187924156446407635495202401 : Rat) / 5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625)
def q11EdgeS000G035082P02LogP5 : Rat := ((109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249 : Rat) / 1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625)
def q11EdgeS000G035082P02LogP6 : Rat := ((70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601 : Rat) / 432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625)
theorem q11EdgeS000G035082P02LogH6_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 6 0 = q11EdgeS000G035082P02LogH6 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P02LogH5_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 5 1 = q11EdgeS000G035082P02LogH5 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274995304198598830772025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH6)) = q11EdgeS000G035082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 5 0 q11EdgeS000G035082P02LogH6 q11EdgeS000G035082P02LogH5 q11EdgeS000G035082P02LogH6_exact hBridge32
theorem q11EdgeS000G035082P02LogH4_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 4 2 = q11EdgeS000G035082P02LogH4 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH4 = N3.frac (336748291794325340103124) (3024948346184587138492275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (1 : Int) * (3024948346184587138492275 : Int) = (642919996037880270649 : Int) * 274995304198598830772025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH5) = N3.frac (642919996037880270649) (3024948346184587138492275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3024948346184587138492275 + (642919996037880270649 : Int) * 9) * (3024948346184587138492275 : Int) = (336748291794325340103124 : Int) * 9 * 3024948346184587138492275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH5)) = N3.frac (336748291794325340103124) (3024948346184587138492275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336748291794325340103124 : Int) * 3024948346184587138492275 = (336748291794325340103124 : Int) * 3024948346184587138492275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH5)) = q11EdgeS000G035082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 4 1 q11EdgeS000G035082P02LogH5 q11EdgeS000G035082P02LogH4 q11EdgeS000G035082P02LogH5_exact hBridge32
theorem q11EdgeS000G035082P02LogH3_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 3 3 = q11EdgeS000G035082P02LogH3 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH3 = N3.frac (833362106117062179140611878117120449807581459207) (5822926134508552894735420873841587652429240248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH4 = N3.frac (336748291794325340103124) (3024948346184587138492275) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3024948346184587138492275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (831846590644078984962202981977369664632748606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (336748291794325340103124 : Int) * (831846590644078984962202981977369664632748606875 : Int) = (216502210426170596915556591392969310690407476 : Int) * 274995304198598830772025 * 3024948346184587138492275 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH4) = N3.frac (216502210426170596915556591392969310690407476) (831846590644078984962202981977369664632748606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831846590644078984962202981977369664632748606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5822926134508552894735420873841587652429240248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 831846590644078984962202981977369664632748606875 + (216502210426170596915556591392969310690407476 : Int) * 7) * (5822926134508552894735420873841587652429240248125 : Int) = (833362106117062179140611878117120449807581459207 : Int) * 7 * 831846590644078984962202981977369664632748606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH4)) = N3.frac (833362106117062179140611878117120449807581459207) (5822926134508552894735420873841587652429240248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5822926134508552894735420873841587652429240248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5822926134508552894735420873841587652429240248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (833362106117062179140611878117120449807581459207 : Int) * 5822926134508552894735420873841587652429240248125 = (833362106117062179140611878117120449807581459207 : Int) * 5822926134508552894735420873841587652429240248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH4)) = q11EdgeS000G035082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 3 2 q11EdgeS000G035082P02LogH4 q11EdgeS000G035082P02LogH3 q11EdgeS000G035082P02LogH4_exact hBridge32
theorem q11EdgeS000G035082P02LogH2_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 2 4 = q11EdgeS000G035082P02LogH2 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH2 = N3.frac (320791253898993044348495736776248487263903443948605339095462654774655968) (1601277343685150715873112841651546337983055473764615283433218896308703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH3 = N3.frac (833362106117062179140611878117120449807581459207) (5822926134508552894735420873841587652429240248125) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5822926134508552894735420873841587652429240248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (833362106117062179140611878117120449807581459207 : Int) * (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) = (535785161962901173873168445939219667292349195682282408818875512915343 : Int) * 274995304198598830772025 * 5822926134508552894735420873841587652429240248125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH3) = N3.frac (535785161962901173873168445939219667292349195682282408818875512915343) (1601277343685150715873112841651546337983055473764615283433218896308703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1601277343685150715873112841651546337983055473764615283433218896308703125 + (535785161962901173873168445939219667292349195682282408818875512915343 : Int) * 5) * (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) = (320791253898993044348495736776248487263903443948605339095462654774655968 : Int) * 5 * 1601277343685150715873112841651546337983055473764615283433218896308703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH3)) = N3.frac (320791253898993044348495736776248487263903443948605339095462654774655968) (1601277343685150715873112841651546337983055473764615283433218896308703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (320791253898993044348495736776248487263903443948605339095462654774655968 : Int) * 1601277343685150715873112841651546337983055473764615283433218896308703125 = (320791253898993044348495736776248487263903443948605339095462654774655968 : Int) * 1601277343685150715873112841651546337983055473764615283433218896308703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH3)) = q11EdgeS000G035082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 2 3 q11EdgeS000G035082P02LogH3 q11EdgeS000G035082P02LogH2 q11EdgeS000G035082P02LogH3_exact hBridge32
theorem q11EdgeS000G035082P02LogH1_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 1 5 = q11EdgeS000G035082P02LogH1 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH1 = N3.frac (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607) (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH2 = N3.frac (320791253898993044348495736776248487263903443948605339095462654774655968) (1601277343685150715873112841651546337983055473764615283433218896308703125) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1601277343685150715873112841651546337983055473764615283433218896308703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (320791253898993044348495736776248487263903443948605339095462654774655968 : Int) * (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) = (206243111685727251996088634722692208711821808580257060761809865116893742058672148173703083232 : Int) * 274995304198598830772025 * 1601277343685150715873112841651546337983055473764615283433218896308703125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH2) = N3.frac (206243111685727251996088634722692208711821808580257060761809865116893742058672148173703083232) (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 + (206243111685727251996088634722692208711821808580257060761809865116893742058672148173703083232 : Int) * 3) * (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) = (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607 : Int) * 3 * 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH2)) = N3.frac (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607) (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607 : Int) * 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 = (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607 : Int) * 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH2)) = q11EdgeS000G035082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 1 4 q11EdgeS000G035082P02LogH2 q11EdgeS000G035082P02LogH1 q11EdgeS000G035082P02LogH2_exact hBridge32
theorem q11EdgeS000G035082P02LogH0_exact : hsum (q11EdgeS000G035082P02LogY ^ 2) 0 6 = q11EdgeS000G035082P02LogH0 := by
  have hBridge1 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt2 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge6 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge8 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P02LogH0 = N3.frac (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068) (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P02LogH1 = N3.frac (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607) (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125) := rfl
  have hInt19 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (642919996037880270649 : Int) * (146987493189359830450312506341676681380594954757586537996388772169129915021543864769863796442607 : Int) * (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) = (94501198538921175459706589360447335913357624349516793841153405662764045163522761435523825192733603377684596555141943 : Int) * 274995304198598830772025 * 440343750233022309594949253120861967515649398847018842806880886912039063838455577865070280078125 := rfl
  have hBridge23 : ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH1) = N3.frac (94501198538921175459706589360447335913357624349516793841153405662764045163522761435523825192733603377684596555141943) (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 + (94501198538921175459706589360447335913357624349516793841153405662764045163522761435523825192733603377684596555141943 : Int) * 1) * (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) = (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068 : Int) * 1 * 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH1)) = N3.frac (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068) (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068 : Int) * 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 = (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068 : Int) * 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P02LogY ^ 2) * q11EdgeS000G035082P02LogH1)) = q11EdgeS000G035082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 0 5 q11EdgeS000G035082P02LogH1 q11EdgeS000G035082P02LogH0 q11EdgeS000G035082P02LogH1_exact hBridge32
theorem q11EdgeS000G035082P02LogP0_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P02LogP0 := by
  have hBridge1 : q11EdgeS000G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P02LogP1_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P02LogP1 := by
  have hBridge1 : q11EdgeS000G035082P02LogP1 = N3.frac (642919996037880270649) (274995304198598830772025) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (642919996037880270649 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 1 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP0 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (642919996037880270649 : Int) * 274995304198598830772025 = (642919996037880270649 : Int) * 274995304198598830772025 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP0 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 0 q11EdgeS000G035082P02LogP0 q11EdgeS000G035082P02LogP1 q11EdgeS000G035082P02LogP0_exact hBridge19
theorem q11EdgeS000G035082P02LogP2_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P02LogP2 := by
  have hBridge1 : q11EdgeS000G035082P02LogP2 = N3.frac (413346121305347982909702909712441490881201) (75622417331279907723836634725215424057522600625) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP1 = N3.frac (642919996037880270649) (274995304198598830772025) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75622417331279907723836634725215424057522600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642919996037880270649 : Int) * (642919996037880270649 : Int) * (75622417331279907723836634725215424057522600625 : Int) = (413346121305347982909702909712441490881201 : Int) * 274995304198598830772025 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP1 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (413346121305347982909702909712441490881201) (75622417331279907723836634725215424057522600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75622417331279907723836634725215424057522600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75622417331279907723836634725215424057522600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413346121305347982909702909712441490881201 : Int) * 75622417331279907723836634725215424057522600625 = (413346121305347982909702909712441490881201 : Int) * 75622417331279907723836634725215424057522600625 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP1 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 1 q11EdgeS000G035082P02LogP1 q11EdgeS000G035082P02LogP2 q11EdgeS000G035082P02LogP1_exact hBridge19
theorem q11EdgeS000G035082P02LogP3_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P02LogP3 := by
  have hBridge1 : q11EdgeS000G035082P02LogP3 = N3.frac (265748486671907502897675229837257017215665877832352959386169449) (20795809658248710595754712229240861532247473685254743940691154497515625) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP2 = N3.frac (413346121305347982909702909712441490881201) (75622417331279907723836634725215424057522600625) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (75622417331279907723836634725215424057522600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20795809658248710595754712229240861532247473685254743940691154497515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413346121305347982909702909712441490881201 : Int) * (642919996037880270649 : Int) * (20795809658248710595754712229240861532247473685254743940691154497515625 : Int) = (265748486671907502897675229837257017215665877832352959386169449 : Int) * 75622417331279907723836634725215424057522600625 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP2 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (265748486671907502897675229837257017215665877832352959386169449) (20795809658248710595754712229240861532247473685254743940691154497515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20795809658248710595754712229240861532247473685254743940691154497515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20795809658248710595754712229240861532247473685254743940691154497515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265748486671907502897675229837257017215665877832352959386169449 : Int) * 20795809658248710595754712229240861532247473685254743940691154497515625 = (265748486671907502897675229837257017215665877832352959386169449 : Int) * 20795809658248710595754712229240861532247473685254743940691154497515625 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP2 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 2 q11EdgeS000G035082P02LogP2 q11EdgeS000G035082P02LogP3 q11EdgeS000G035082P02LogP2_exact hBridge19
theorem q11EdgeS000G035082P02LogP4_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P02LogP4 := by
  have hBridge1 : q11EdgeS000G035082P02LogP4 = N3.frac (170855015998175449675037372651126051618406413349216729174187924156446407635495202401) (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP3 = N3.frac (265748486671907502897675229837257017215665877832352959386169449) (20795809658248710595754712229240861532247473685254743940691154497515625) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (20795809658248710595754712229240861532247473685254743940691154497515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (265748486671907502897675229837257017215665877832352959386169449 : Int) * (642919996037880270649 : Int) * (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 : Int) = (170855015998175449675037372651126051618406413349216729174187924156446407635495202401 : Int) * 20795809658248710595754712229240861532247473685254743940691154497515625 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP3 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (170855015998175449675037372651126051618406413349216729174187924156446407635495202401) (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170855015998175449675037372651126051618406413349216729174187924156446407635495202401 : Int) * 5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 = (170855015998175449675037372651126051618406413349216729174187924156446407635495202401 : Int) * 5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP3 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 3 q11EdgeS000G035082P02LogP3 q11EdgeS000G035082P02LogP4 q11EdgeS000G035082P02LogP3_exact hBridge19
theorem q11EdgeS000G035082P02LogP5_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P02LogP5 := by
  have hBridge1 : q11EdgeS000G035082P02LogP5 = N3.frac (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249) (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP4 = N3.frac (170855015998175449675037372651126051618406413349216729174187924156446407635495202401) (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170855015998175449675037372651126051618406413349216729174187924156446407635495202401 : Int) * (642919996037880270649 : Int) * (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 : Int) = (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249 : Int) * 5718750003026263760973366923647558019683758426584660296193258271584922906992929582663250390625 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP4 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249) (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249 : Int) * 1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 = (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249 : Int) * 1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP4 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 4 q11EdgeS000G035082P02LogP4 q11EdgeS000G035082P02LogP5 q11EdgeS000G035082P02LogP4_exact hBridge19
theorem q11EdgeS000G035082P02LogP6_exact : (q11EdgeS000G035082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P02LogP6 := by
  have hBridge1 : q11EdgeS000G035082P02LogP6 = N3.frac (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601) (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625) := rfl
  have hBridge2 : q11EdgeS000G035082P02LogP5 = N3.frac (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249) (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625) := rfl
  have hBridge3 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hInt4 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge8 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge10 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge9.trans hBridge8
  have hInt11 : (1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109846106208598930360123339848590165277216170286772745531547679755187600603060619924966448802090914628249 : Int) * (642919996037880270649 : Int) * (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 : Int) = (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601 : Int) * 1572629396717945387011584786359066618743141086676527713557103131200467348418272548524418411458566897630763851572265625 * 274995304198598830772025 := rfl
  have hBridge15 : (q11EdgeS000G035082P02LogP5 * (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601) (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601 : Int) * 432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 = (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601 : Int) * 432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 := rfl
  have hBridge19 : (q11EdgeS000G035082P02LogP5 * (q11EdgeS000G035082P02LogY ^ 2)) = q11EdgeS000G035082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02LogY ^ 2) 5 q11EdgeS000G035082P02LogP5 q11EdgeS000G035082P02LogP6 q11EdgeS000G035082P02LogP5_exact hBridge19
def q11EdgeS000G035082P02LogPositive : QI := ⟨((177229534933 : Rat) / 137438953472), ((708918139733 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P02LogPositive_exact : logPos q11EdgeS000G035082P02LogArgument q11EdgeS000G035082P02LogK = q11EdgeS000G035082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P02LogArgument q11EdgeS000G035082P02LogK q11EdgeS000G035082P02LogDown q11EdgeS000G035082P02LogUp q11EdgeS000G035082P02LogY q11EdgeS000G035082P02LogH0 q11EdgeS000G035082P02LogP6 q11EdgeS000G035082P02LogPositive
    q11EdgeS000G035082P02LogDown_exact q11EdgeS000G035082P02LogUp_exact q11EdgeS000G035082P02LogY_exact q11EdgeS000G035082P02LogH0_exact q11EdgeS000G035082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02LogDown = N3.frac (249522039851) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G035082P02LogUp = N3.frac (998088159405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P02LogY = N3.frac (-25355867093) (524399946795) := rfl
  have hBridge7 : q11EdgeS000G035082P02LogH0 = N3.frac (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068) (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125) := rfl
  have hBridge8 : q11EdgeS000G035082P02LogP6 = N3.frac (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601) (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249522039851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249522039850 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524399946795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524399946794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25355867093 : Int) * 1 < (0 : Int) * 524399946795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25355867092 rfl
  have hBridge16 : q11EdgeS000G035082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P02LogY) = N3.frac (25355867093) (524399946795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25355867093) (524399946795))
  have hInt18 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25355867093 : Int) * (121186964745820715975351735139008576979135221298442150737738094508098749873370508997815741507502384720946501167619595068 : Int) * (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) = (-3072800571499106601477120460111639357670012105318442062055159023790425113908633206094376568967473929364873376769531767726686297324 : Int) * 524399946795 * 121092463547281794799892028549648129643221863674092633943896941102435985828206986236380217682309651117568816571064453125 := rfl
  have hBridge22 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0) = N3.frac (-3072800571499106601477120460111639357670012105318442062055159023790425113908633206094376568967473929364873376769531767726686297324) (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3072800571499106601477120460111639357670012105318442062055159023790425113908633206094376568967473929364873376769531767726686297324 : Int) * (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) = (-6145601142998213202954240920223278715340024210636884124110318047580850227817266412188753137934947858729746753539063535453372594648 : Int) * 1 * 63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) = N3.frac (-6145601142998213202954240920223278715340024210636884124110318047580850227817266412188753137934947858729746753539063535453372594648) (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226784989725665135816826512032219617375454972166947104887369345345929157614780106064221865668374961605287852596819082294953554812418356212315526123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25355867093 : Int) * (70622258168408999705655302948095604816153561233687843053793875687506324635943815722529801464485946777297794250226025340963601 : Int) * (226784989725665135816826512032219617375454972166947104887369345345929157614780106064221865668374961605287852596819082294953554812418356212315526123046875 : Int) = (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 524399946795 * 432465699342110353382547413712156300401851516108804384928120986740286531525028634350439275902930274639002888567825645587561076084297119140625 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) = N3.frac (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893) (226784989725665135816826512032219617375454972166947104887369345345929157614780106064221865668374961605287852596819082294953554812418356212315526123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (524399946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25355867093 : Int) * (-25355867093 : Int) * (274995304198598830772025 : Int) = (642919996037880270649 : Int) * 524399946795 * 524399946795 := rfl
  have hBridge37 : (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) = N3.frac (642919996037880270649) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P02LogY ^ 2) = (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogY) := pow_two q11EdgeS000G035082P02LogY
  have hBridge39 : (q11EdgeS000G035082P02LogY ^ 2) = N3.frac (642919996037880270649) (274995304198598830772025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274995304198598830772025 - (642919996037880270649 : Int) * 1) * (274995304198598830772025 : Int) = (274352384202560950501376 : Int) * 1 * 274995304198598830772025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2)) = N3.frac (274352384202560950501376) (274995304198598830772025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (226784989725665135816826512032219617375454972166947104887369345345929157614780106064221865668374961605287852596819082294953554812418356212315526123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274995304198598830772025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (226254782109499527642042116321833729554037378406281667873985938031704057647918725411204693507758887745217984278293414623064838773186264616140800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (274352384202560950501376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 274995304198598830772025 * (226254782109499527642042116321833729554037378406281667873985938031704057647918725411204693507758887745217984278293414623064838773186264616140800000000000 : Int) = (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 226784989725665135816826512032219617375454972166947104887369345345929157614780106064221865668374961605287852596819082294953554812418356212315526123046875 * (274352384202560950501376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))) = N3.frac (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893) (226254782109499527642042116321833729554037378406281667873985938031704057647918725411204693507758887745217984278293414623064838773186264616140800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (226254782109499527642042116321833729554037378406281667873985938031704057647918725411204693507758887745217984278293414623064838773186264616140800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * (113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 : Int) = (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 1 * 226254782109499527642042116321833729554037378406281667873985938031704057647918725411204693507758887745217984278293414623064838773186264616140800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2)))) = N3.frac (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893) (113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G035082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G035082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998088159405 : Int) * 274877906944 - (249522039851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998088159404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249522039851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (998088159404 : Int) = (1 : Int) * 1099511627776 * (249522039851 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) / q11EdgeS000G035082P02LogDown) = N3.frac (1) (998088159404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6145601142998213202954240920223278715340024210636884124110318047580850227817266412188753137934947858729746753539063535453372594648 : Int) * 113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 - (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375) * (248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000 : Int) = (-24086576084850625495212511847115947421159504122751524188182375395543252786316349282723457688673589731953471424826169189639923410255787024975536594903531 : Int) * 63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 * 113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) = N3.frac (-24086576084850625495212511847115947421159504122751524188182375395543252786316349282723457688673589731953471424826169189639923410255787024975536594903531) (248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24086576084850625495212511847115947421159504122751524188182375395543252786316349282723457688673589731953471424826169189639923410255787024975536594903531 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000) * (12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000 : Int) = (15670640888253855009899046148605139602670160552146561183235502790894639323757013735584796267108117611526199281420831206571021687455836156556707938632028651101729 : Int) * 248880260320449480406246327954017102509441116246909834661384531834874463412710597952325162858534776519739782706122756085371322650504891077754880000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogK : Rat) * L2.lo)) = N3.frac (15670640888253855009899046148605139602670160552146561183235502790894639323757013735584796267108117611526199281420831206571021687455836156556707938632028651101729) (12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6145601142998213202954240920223278715340024210636884124110318047580850227817266412188753137934947858729746753539063535453372594648 : Int) * 113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 + (1790688591925712207801671982022563233175840398120026062721840761349774368065903002075749411665182426051434540690790683755123075506681893 : Int) * 63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375) * (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) = (-40144293474751029360304512289970388489671305372455497024141039445714294683694998906193730331167300997760100163372490938879907284627964170723340609172003 : Int) * 63500881441470050159935487443180100200876807643074920460080966929080679613205117592605083445993699258768099699617313555265771484375 * 113127391054749763821021058160916864777018689203140833936992969015852028823959362705602346753879443872608992139146707311532419386593132308070400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) = N3.frac (-40144293474751029360304512289970388489671305372455497024141039445714294683694998906193730331167300997760100163372490938879907284627964170723340609172003) (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998088159404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40144293474751029360304512289970388489671305372455497024141039445714294683694998906193730331167300997760100163372490938879907284627964170723340609172003 : Int) * 998088159404 + (1 : Int) * 414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000) * (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) = (-40144293474335434375072836551150727555517740132682896766081017161137000929070299370522614278138618201807499903504348570182118659202830491312140609172003 : Int) * 414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 * 998088159404 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) / q11EdgeS000G035082P02LogDown)) = N3.frac (-40144293474335434375072836551150727555517740132682896766081017161137000929070299370522614278138618201807499903504348570182118659202830491312140609172003) (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40144293474335434375072836551150727555517740132682896766081017161137000929070299370522614278138618201807499903504348570182118659202830491312140609172003 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000) * (4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000 : Int) = (5223546962755343676324854094409174298687276054801617730569917716290317142720387044740499114566895974785647511262032107928786717761097961078131078416101656196597 : Int) * 414800433867415800677077213256695170849068527078183057768974219724790772354517663253875271430891294199566304510204593475618871084174818462924800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) / q11EdgeS000G035082P02LogDown)) + ((q11EdgeS000G035082P02LogK : Rat) * L2.hi)) = N3.frac (5223546962755343676324854094409174298687276054801617730569917716290317142720387044740499114566895974785647511262032107928786717761097961078131078416101656196597) (4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417836279464 : Int) * 12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000 ≤ (15670640888253855009899046148605139602670160552146561183235502790894639323757013735584796267108117611526199281420831206571021687455836156556707938632028651101729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10093733240984772903889821225482185109154825538675482620850247820000557492859986655217339325951941904090465020219054346249598484822097352739336861931628558024704 rfl
  have hInt115 : (15670640888253855009899046148605139602670160552146561183235502790894639323757013735584796267108117611526199281420831206571021687455836156556707938632028651101729 : Int) * 1099511627776 < ((1417836279464 : Int)+1) * 12152356460959447285461246482129741333468804504243644270575416593499729658823759665640877092701893384752919077447400199481021613794184134656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058623219974674381571425256647556224313978965568161649725168773499172165963773010423537766749951480662454057228345853231423128972086781916663138068371441975295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogK : Rat) * L2.lo))) = N3.frac (1417836279464) 1099511627776 := root129_rdn_cert (1417836279464 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417836279466 : Int)-1) * 4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000 < (5223546962755343676324854094409174298687276054801617730569917716290317142720387044740499114566895974785647511262032107928786717761097961078131078416101656196597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3776350444525899154812260248337561348313292875162411876720152796438997558170463656201699480504700101132852364666630341167724228746058065502231853009884541878271 rfl
  have hInt119 : (5223546962755343676324854094409174298687276054801617730569917716290317142720387044740499114566895974785647511262032107928786717761097961078131078416101656196597 : Int) * 1099511627776 ≤ (1417836279466 : Int) * 4050785486986482428487082160709913777822934834747881423525138864499909886274586555213625697567297794917639692482466733160340537931394711552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274435042460583273674821912372352429509641959585469546804986068060912328104122899011926217062597693784787327815836391992616309185336646049768146990115458121728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) / q11EdgeS000G035082P02LogDown)) + ((q11EdgeS000G035082P02LogK : Rat) * L2.hi))) = N3.frac (1417836279466) 1099511627776 := root129_rup_cert (1417836279466 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P02LogPositive.lo = N3.frac (177229534933) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G035082P02LogPositive.hi = N3.frac (708918139733) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417836279464 : Int) * 137438953472 = (177229534933 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogK : Rat) * L2.lo))) = q11EdgeS000G035082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417836279466 : Int) * 549755813888 = (708918139733 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P02LogY * q11EdgeS000G035082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P02LogY) * q11EdgeS000G035082P02LogP6) / ((1 : Rat) - (q11EdgeS000G035082P02LogY ^ 2))))) + ((q11EdgeS000G035082P02LogUp - q11EdgeS000G035082P02LogDown) / q11EdgeS000G035082P02LogDown)) + ((q11EdgeS000G035082P02LogK : Rat) * L2.hi))) = q11EdgeS000G035082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P02LogValue : QI := ⟨((177229534933 : Rat) / 137438953472), ((708918139733 : Rat) / 549755813888)⟩
theorem q11EdgeS000G035082P02LogValue_exact : logI q11EdgeS000G035082P02LogArgument = q11EdgeS000G035082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P02LogArgument q11EdgeS000G035082P02LogK q11EdgeS000G035082P02LogPositive q11EdgeS000G035082P02LogValue q11EdgeS000G035082P02LogK_exact q11EdgeS000G035082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02LogArgument = N3.frac (9091030286272322150127108931517008329641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (9091030286272322150127108931517008329641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9091030286272322150127108931517008329640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P02LogPositive.lo = N3.frac (177229534933) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G035082P02LogPositive.hi = N3.frac (708918139733) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G035082P02LogValue.lo = N3.frac (177229534933) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G035082P02LogValue.hi = N3.frac (708918139733) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177229534933 : Int) * 137438953472 = (177229534933 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G035082P02LogPositive.lo = q11EdgeS000G035082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708918139733 : Int) * 549755813888 = (708918139733 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G035082P02LogPositive.hi = q11EdgeS000G035082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P02AtanMagnitude : Rat := ((95295886057525023629 : Rat) / 3118394905000000000)
def q11EdgeS000G035082P02AtanReduced : Rat := ((3118394905000000000 : Rat) / 95295886057525023629)
def q11EdgeS000G035082P02AtanRatio : Rat := ((3118394905000000000 : Rat) / 95295886057525023629)
def q11EdgeS000G035082P02AtanDown : Rat := ((35979637735 : Rat) / 1099511627776)
def q11EdgeS000G035082P02AtanUp : Rat := ((4497454717 : Rat) / 137438953472)
def q11EdgeS000G035082P02AtanIndex : Nat := 0
theorem q11EdgeS000G035082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P02AtanArgument = q11EdgeS000G035082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P02AtanArgument = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (95295886057525023629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95295886057525023629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P02AtanMagnitude = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95295886057525023629 : Int) * 3118394905000000000 = (95295886057525023629 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082P02AtanArgument = q11EdgeS000G035082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P02AtanMagnitude = q11EdgeS000G035082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P02AtanMagnitude = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (95295886057525023629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92177491152525023628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (95295886057525023629 : Int) = (3118394905000000000 : Int) * 1 * (95295886057525023629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P02AtanMagnitude) = N3.frac (3118394905000000000) (95295886057525023629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P02AtanReduced = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hInt14 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 95295886057525023629 = (3118394905000000000 : Int) * 95295886057525023629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P02AtanMagnitude) = q11EdgeS000G035082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P02AtanIndex_exact : atIdx q11EdgeS000G035082P02AtanReduced = q11EdgeS000G035082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P02AtanReduced = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (95295886057525023629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95295886057525023628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 95295886057525023629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70348726817525023628 rfl
  have hBridge13 : q11EdgeS000G035082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P02AtanIndex]
theorem q11EdgeS000G035082P02AtanRatio_exact : (q11EdgeS000G035082P02AtanReduced - (q11EdgeS000G035082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P02AtanReduced * ((q11EdgeS000G035082P02AtanIndex : Rat) / 4)) = q11EdgeS000G035082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P02AtanReduced = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 95295886057525023629) * (95295886057525023629 : Int) = (3118394905000000000 : Int) * 95295886057525023629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P02AtanReduced - ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (95295886057525023629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95295886057525023629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P02AtanReduced * ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P02AtanReduced * ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (95295886057525023629 : Int) = (3118394905000000000 : Int) * 95295886057525023629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P02AtanReduced - ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P02AtanReduced * ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (95295886057525023629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P02AtanRatio = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hInt35 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95295886057525023629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 95295886057525023629 = (3118394905000000000 : Int) * 95295886057525023629 := rfl
  have hBridge38 : ((q11EdgeS000G035082P02AtanReduced - ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P02AtanReduced * ((q11EdgeS000G035082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P02AtanDown_exact : rdn q11EdgeS000G035082P02AtanRatio = q11EdgeS000G035082P02AtanDown := by
  have hBridge1 : q11EdgeS000G035082P02AtanRatio = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hInt2 : 0 < (95295886057525023629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35979637735 : Int) * 95295886057525023629 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59347160411264959685 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((35979637735 : Int)+1) * 95295886057525023629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35948725646260063943 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P02AtanRatio) = N3.frac (35979637735) 1099511627776 := root129_rdn_cert (35979637735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35979637735 : Int) * 1099511627776 = (35979637735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P02AtanRatio) = q11EdgeS000G035082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P02AtanUp_exact : rup q11EdgeS000G035082P02AtanRatio = q11EdgeS000G035082P02AtanUp := by
  have hBridge1 : q11EdgeS000G035082P02AtanRatio = N3.frac (3118394905000000000) (95295886057525023629) := rfl
  have hInt2 : 0 < (95295886057525023629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35979637736 : Int)-1) * 95295886057525023629 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59347160411264959684 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (35979637736 : Int) * 95295886057525023629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35948725646260063944 rfl
  have hBridge5 : (rup q11EdgeS000G035082P02AtanRatio) = N3.frac (35979637736) 1099511627776 := root129_rup_cert (35979637736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P02AtanUp = N3.frac (4497454717) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35979637736 : Int) * 137438953472 = (4497454717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P02AtanRatio) = q11EdgeS000G035082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P02AtanH0 : Rat := ((1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G035082P02AtanH1 : Rat := ((493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G035082P02AtanH2 : Rat := ((1223489272993012010008879054682671724474387044265573180226451882013987255893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G035082P02AtanH3 : Rat := ((144568262982075984213752839457194908341395672584799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G035082P02AtanH4 : Rat := ((13286533206777044398395911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P02AtanP1 : Rat := ((1294534331541835930225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P02AtanP2 : Rat := ((1675819135540467988184752284232791068550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P02AtanP3 : Rat := ((2169405404411897070706089033179937597277426423083074639380140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P02AtanP4 : Rat := ((2808369775043601418202029232557013668978003013835836759058248758351941787938187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P02AtanP5 : Rat := ((3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P02AtanP6 : Rat := ((4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P02AtanH6_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 6 0 = q11EdgeS000G035082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P02AtanH5_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 5 1 = q11EdgeS000G035082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1294534331541835930225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH6)) = q11EdgeS000G035082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 5 0 q11EdgeS000G035082P02AtanH6 q11EdgeS000G035082P02AtanH5 q11EdgeS000G035082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc13d8405102640e : q11EdgeS000G035082P02AtanH4 = N3.frac (13286533206777044398395911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanH4_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 4 2 = q11EdgeS000G035082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH4 = N3.frac (13286533206777044398395911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc13d8405102640e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1294534331541835930225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1294534331541835930225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH5) = N3.frac (-1294534331541835930225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1294534331541835930225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286533206777044398395911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH5)) = N3.frac (13286533206777044398395911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286533206777044398395911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286533206777044398395911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH5)) = q11EdgeS000G035082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 4 1 q11EdgeS000G035082P02AtanH5 q11EdgeS000G035082P02AtanH4 q11EdgeS000G035082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0afe60c5b3b3195 : q11EdgeS000G035082P02AtanH3 = N3.frac (144568262982075984213752839457194908341395672584799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanH3_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 3 3 = q11EdgeS000G035082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH3 = N3.frac (144568262982075984213752839457194908341395672584799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0afe60c5b3b3195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH4 = N3.frac (13286533206777044398395911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc13d8405102640e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1294534331541835930225 : Int) * (13286533206777044398395911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17199873383343526915994140245301514934521309975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH4) = N3.frac (-17199873383343526915994140245301514934521309975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17199873383343526915994140245301514934521309975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144568262982075984213752839457194908341395672584799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH4)) = N3.frac (144568262982075984213752839457194908341395672584799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144568262982075984213752839457194908341395672584799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144568262982075984213752839457194908341395672584799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH4)) = q11EdgeS000G035082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 3 2 q11EdgeS000G035082P02AtanH4 q11EdgeS000G035082P02AtanH3 q11EdgeS000G035082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5854759e6ca619a9 : q11EdgeS000G035082P02AtanH2 = N3.frac (1223489272993012010008879054682671724474387044265573180226451882013987255893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanH2_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 2 4 = q11EdgeS000G035082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH2 = N3.frac (1223489272993012010008879054682671724474387044265573180226451882013987255893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5854759e6ca619a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH3 = N3.frac (144568262982075984213752839457194908341395672584799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0afe60c5b3b3195
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1294534331541835930225 : Int) * (144568262982075984213752839457194908341395672584799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-187148579681666078469222666434161398811859253846151550364243096359649775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH3) = N3.frac (-187148579681666078469222666434161398811859253846151550364243096359649775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-187148579681666078469222666434161398811859253846151550364243096359649775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223489272993012010008879054682671724474387044265573180226451882013987255893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH3)) = N3.frac (1223489272993012010008879054682671724474387044265573180226451882013987255893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223489272993012010008879054682671724474387044265573180226451882013987255893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223489272993012010008879054682671724474387044265573180226451882013987255893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH3)) = q11EdgeS000G035082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 2 3 q11EdgeS000G035082P02AtanH3 q11EdgeS000G035082P02AtanH2 q11EdgeS000G035082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dd9f2a340c1077d : q11EdgeS000G035082P02AtanH1 = N3.frac (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanH1_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 1 5 = q11EdgeS000G035082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH1 = N3.frac (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dd9f2a340c1077d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH2 = N3.frac (1223489272993012010008879054682671724474387044265573180226451882013987255893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5854759e6ca619a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1294534331541835930225 : Int) * (1223489272993012010008879054682671724474387044265573180226451882013987255893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-316769773632523123680857436696260570247714207000457113302463482327495811318444258768215753613185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH2) = N3.frac (-316769773632523123680857436696260570247714207000457113302463482327495811318444258768215753613185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-316769773632523123680857436696260570247714207000457113302463482327495811318444258768215753613185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH2)) = N3.frac (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH2)) = q11EdgeS000G035082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 1 4 q11EdgeS000G035082P02AtanH2 q11EdgeS000G035082P02AtanH1 q11EdgeS000G035082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0fb763e239db762 : q11EdgeS000G035082P02AtanH0 = N3.frac (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanH0_exact : hsum (-q11EdgeS000G035082P02AtanDown ^ 2) 0 6 = q11EdgeS000G035082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge8 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (-1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P02AtanH0 = N3.frac (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0fb763e239db762
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P02AtanH1 = N3.frac (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dd9f2a340c1077d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1294534331541835930225 : Int) * (493096235524097705909569156688470277902977030457386332744464147924605260844009522796536026328735871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-638330005639983515563924025637242930361780526591343061862584370511862018595670857626385682364087918074242993311610600975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH1) = N3.frac (-638330005639983515563924025637242930361780526591343061862584370511862018595670857626385682364087918074242993311610600975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-638330005639983515563924025637242930361780526591343061862584370511862018595670857626385682364087918074242993311610600975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH1)) = N3.frac (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P02AtanDown ^ 2)) * q11EdgeS000G035082P02AtanH1)) = q11EdgeS000G035082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P02AtanDown ^ 2) 0 5 q11EdgeS000G035082P02AtanH1 q11EdgeS000G035082P02AtanH0 q11EdgeS000G035082P02AtanH1_exact hBridge33
theorem q11EdgeS000G035082P02AtanP0_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68582fc273011921 : q11EdgeS000G035082P02AtanP1 = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP1_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP1 = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68582fc273011921
  have hBridge2 : q11EdgeS000G035082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP0 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1294534331541835930225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1294534331541835930225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP0 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 0 q11EdgeS000G035082P02AtanP0 q11EdgeS000G035082P02AtanP1 q11EdgeS000G035082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_047d3b4f6bf65f46 : q11EdgeS000G035082P02AtanP2 = N3.frac (1675819135540467988184752284232791068550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP2_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP2 = N3.frac (1675819135540467988184752284232791068550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_047d3b4f6bf65f46
  have hBridge2 : q11EdgeS000G035082P02AtanP1 = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68582fc273011921
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1294534331541835930225 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1675819135540467988184752284232791068550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP1 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (1675819135540467988184752284232791068550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1675819135540467988184752284232791068550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1675819135540467988184752284232791068550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP1 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 1 q11EdgeS000G035082P02AtanP1 q11EdgeS000G035082P02AtanP2 q11EdgeS000G035082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6cc64702a9eb20e : q11EdgeS000G035082P02AtanP3 = N3.frac (2169405404411897070706089033179937597277426423083074639380140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP3_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP3 = N3.frac (2169405404411897070706089033179937597277426423083074639380140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6cc64702a9eb20e
  have hBridge2 : q11EdgeS000G035082P02AtanP2 = N3.frac (1675819135540467988184752284232791068550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_047d3b4f6bf65f46
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1675819135540467988184752284232791068550625 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2169405404411897070706089033179937597277426423083074639380140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP2 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (2169405404411897070706089033179937597277426423083074639380140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2169405404411897070706089033179937597277426423083074639380140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2169405404411897070706089033179937597277426423083074639380140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP2 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 2 q11EdgeS000G035082P02AtanP2 q11EdgeS000G035082P02AtanP3 q11EdgeS000G035082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c7ddb9b947b02548 : q11EdgeS000G035082P02AtanP4 = N3.frac (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP4_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP4 = N3.frac (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7ddb9b947b02548
  have hBridge2 : q11EdgeS000G035082P02AtanP3 = N3.frac (2169405404411897070706089033179937597277426423083074639380140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6cc64702a9eb20e
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2169405404411897070706089033179937597277426423083074639380140625 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP3 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP3 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 3 q11EdgeS000G035082P02AtanP3 q11EdgeS000G035082P02AtanP4 q11EdgeS000G035082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d18d1005495adeba : q11EdgeS000G035082P02AtanP5 = N3.frac (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP5_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP5 = N3.frac (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d18d1005495adeba
  have hBridge2 : q11EdgeS000G035082P02AtanP4 = N3.frac (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7ddb9b947b02548
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2808369775043601418202029232557013668978003013835836759058248758351941787938187890625 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP4 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP4 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 4 q11EdgeS000G035082P02AtanP4 q11EdgeS000G035082P02AtanP5 q11EdgeS000G035082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13bc6aac5f5120d0 : q11EdgeS000G035082P02AtanP6 = N3.frac (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanP6_exact : (q11EdgeS000G035082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P02AtanP6 = N3.frac (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13bc6aac5f5120d0
  have hBridge2 : q11EdgeS000G035082P02AtanP5 = N3.frac (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d18d1005495adeba
  have hBridge3 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35979637735 : Int) * (35979637735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1294534331541835930225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P02AtanDown ^ 2) = (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanDown) := pow_two q11EdgeS000G035082P02AtanDown
  have hBridge10 : (q11EdgeS000G035082P02AtanDown ^ 2) = N3.frac (1294534331541835930225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3635531089458364707219338899776262865533466941910695170777272402210287035940581546945073267392627431640625 : Int) * (1294534331541835930225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P02AtanP5 * (q11EdgeS000G035082P02AtanDown ^ 2)) = N3.frac (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P02AtanP5 * (q11EdgeS000G035082P02AtanDown ^ 2)) = q11EdgeS000G035082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P02AtanDown ^ 2) 5 q11EdgeS000G035082P02AtanP5 q11EdgeS000G035082P02AtanP6 q11EdgeS000G035082P02AtanP5_exact hBridge19
def q11EdgeS000G035082P02AtanSeries : QI := ⟨((1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Rat) / (9009 * 2 ^ 520)), ((1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G035082P02AtanShifted : QI := ⟨((1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Rat) / (9009 * 2 ^ 520)), ((1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G035082P02AtanPositive : QI := ⟨((4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G035082P02AtanValue : QI := ⟨((845571011347 : Rat) / 549755813888), ((211392752837 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_275003e2e07db526 : q11EdgeS000G035082P02AtanSeries.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_284a92e03e2339db : q11EdgeS000G035082P02AtanSeries.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanSeries_exact : atser q11EdgeS000G035082P02AtanRatio = q11EdgeS000G035082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P02AtanRatio q11EdgeS000G035082P02AtanDown q11EdgeS000G035082P02AtanUp q11EdgeS000G035082P02AtanH0 q11EdgeS000G035082P02AtanP6 q11EdgeS000G035082P02AtanSeries
    q11EdgeS000G035082P02AtanDown_exact q11EdgeS000G035082P02AtanUp_exact q11EdgeS000G035082P02AtanH0_exact q11EdgeS000G035082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02AtanDown = N3.frac (35979637735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P02AtanUp = N3.frac (4497454717) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G035082P02AtanH0 = N3.frac (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0fb763e239db762
  have hBridge7 : q11EdgeS000G035082P02AtanP6 = N3.frac (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_13bc6aac5f5120d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35979637735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35979637735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (35979637735 : Int) * (1788860835508587669115988062172449985980124333904060551329784349712156940039075277020717844140771429267006655183802402308593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (64362564819928408816281298173549407592970702444126276882350013418315958228072045211600198121835148368465076041347270274885903817556855 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) = N3.frac (64362564819928408816281298173549407592970702444126276882350013418315958228072045211600198121835148368465076041347270274885903817556855) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35979637735 : Int) * (4706319808691546678332778485427640764183309019877427785986554635934575477729144910808608526266552347369609161526725644775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) = N3.frac (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat)) = N3.frac (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((64362564819928408816281298173549407592970702444126276882350013418315958228072045211600198121835148368465076041347270274885903817556855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) - ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat))) = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((64362564819928408816281298173549407592970702444126276882350013418315958228072045211600198121835148368465076041347270274885903817556855 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (169331681781776353843255943681688491251034021668747765843419345381710838849709194342212620694502785505772417780268688219752850130615234375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1011524363556611440326202429463829224400170754938726105264859728283630345138997965360834476339197477155173683373578311803816168268433355801960088652928752696115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) + ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat))) = N3.frac (1011524363556611440326202429463829224400170754938726105264859728283630345138997965360834476339197477155173683373578311803816168268433355801960088652928752696115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4497454717 : Int) * 1099511627776 - (35979637735 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P02AtanUp - q11EdgeS000G035082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1011524363556611440326202429463829224400170754938726105264859728283630345138997965360834476339197477155173683373578311803816168268433355801960088652928752696115 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) + ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P02AtanUp - q11EdgeS000G035082P02AtanDown)) = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P02AtanSeries.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_275003e2e07db526
  have hBridge52 : q11EdgeS000G035082P02AtanSeries.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_284a92e03e2339db
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) - ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat))) = q11EdgeS000G035082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanH0) + ((q11EdgeS000G035082P02AtanDown * q11EdgeS000G035082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P02AtanUp - q11EdgeS000G035082P02AtanDown)) = q11EdgeS000G035082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0268b94839a19589 : q11EdgeS000G035082P02AtanShifted.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b979d57a32a89e96 : q11EdgeS000G035082P02AtanShifted.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanShifted_exact : atanS q11EdgeS000G035082P02AtanReduced = q11EdgeS000G035082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P02AtanReduced q11EdgeS000G035082P02AtanRatio q11EdgeS000G035082P02AtanIndex q11EdgeS000G035082P02AtanSeries q11EdgeS000G035082P02AtanShifted
    q11EdgeS000G035082P02AtanIndex_exact q11EdgeS000G035082P02AtanRatio_exact q11EdgeS000G035082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02AtanSeries.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_275003e2e07db526
  have hBridge5 : q11EdgeS000G035082P02AtanSeries.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_284a92e03e2339db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P02AtanSeries.lo) = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P02AtanSeries.hi) = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P02AtanShifted.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0268b94839a19589
  have hBridge17 : q11EdgeS000G035082P02AtanShifted.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b979d57a32a89e96
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P02AtanSeries.lo) = q11EdgeS000G035082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P02AtanSeries.hi) = q11EdgeS000G035082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_51cbf7ca79563341 : q11EdgeS000G035082P02AtanPositive.lo = N3.frac (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13380ca71f0ffa70 : q11EdgeS000G035082P02AtanPositive.hi = N3.frac (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P02AtanPositive_exact : atanP q11EdgeS000G035082P02AtanMagnitude = q11EdgeS000G035082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P02AtanMagnitude q11EdgeS000G035082P02AtanReduced q11EdgeS000G035082P02AtanShifted q11EdgeS000G035082P02AtanPositive
    q11EdgeS000G035082P02AtanReduced_exact q11EdgeS000G035082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02AtanMagnitude = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (95295886057525023629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92177491152525023628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P02AtanShifted.lo = N3.frac (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0268b94839a19589
  have hBridge24 : q11EdgeS000G035082P02AtanShifted.hi = N3.frac (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b979d57a32a89e96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1011524363584735273015999203476346033843377390187215225932128453381720490188262939355861744810861314837672682541757192626288920534098446614854796815253120891699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P02AtanShifted.hi) = N3.frac (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1011524363556611440091508718514287197973418016995905856390926574250745941680018752661783253693500533796866991090997451092815597224980953929382638371896037852365 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P02AtanShifted.lo) = N3.frac (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P02AtanPositive.lo = N3.frac (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51cbf7ca79563341
  have hBridge46 : q11EdgeS000G035082P02AtanPositive.hi = N3.frac (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13380ca71f0ffa70
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P02AtanShifted.hi) = q11EdgeS000G035082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P02AtanShifted.lo) = q11EdgeS000G035082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P02AtanValue_exact : atanI q11EdgeS000G035082P02AtanArgument = q11EdgeS000G035082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P02AtanArgument q11EdgeS000G035082P02AtanMagnitude q11EdgeS000G035082P02AtanPositive q11EdgeS000G035082P02AtanValue
    q11EdgeS000G035082P02AtanMagnitude_exact q11EdgeS000G035082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02AtanArgument = N3.frac (95295886057525023629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (95295886057525023629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95295886057525023629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P02AtanPositive.lo = N3.frac (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51cbf7ca79563341
  have hBridge10 : q11EdgeS000G035082P02AtanPositive.hi = N3.frac (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13380ca71f0ffa70
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691142022694 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 953965645343522022123217288830927421307008682771199935391310285558807261109284097123735432347894617059447041087679980818260594553517820263992694187248728000112748749737951232 rfl
  have hInt13 : (4535808115095105436770503225363619811144170426789832345847640040260735694879960298615987914621339115534526309628800622942191324150629962609514588622783962864751690519915530557 : Int) * 1099511627776 < ((1691142022694 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1995031953310112188571665309041056654924964136508997133454186907958999676071687209370602593828512438117786772642838887153943231868670330337750976318020110399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P02AtanPositive.lo) = N3.frac (1691142022694) 1099511627776 := root129_rdn_cert (1691142022694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691142022696 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 953965686165227037401777764172851881717281437717373563222676688740948736085335486524940929717569450193378994002948452623131066813488378409987952546559813305878453218101428223 rfl
  have hInt17 : (4535808115097787534499146918358915382774232457004010435778856541084562689260084485127369530018357022627072395077786423851991803990186858848853772279293429145650995725469218499 : Int) * 1099511627776 ≤ (1691142022696 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1995031912488407173293104833699132194514691381562823505622820504776858201095635819969397096458837604983854819727570415349072759608699772191755717958709025094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G035082P02AtanPositive.hi) = N3.frac (1691142022696) 1099511627776 := root129_rup_cert (1691142022696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P02AtanValue.lo = N3.frac (845571011347) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082P02AtanValue.hi = N3.frac (211392752837) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691142022694 : Int) * 549755813888 = (845571011347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P02AtanPositive.lo) = q11EdgeS000G035082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691142022696 : Int) * 137438953472 = (211392752837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P02AtanPositive.hi) = q11EdgeS000G035082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P02 : EV := ⟨⟨((-638492482361 : Rat) / 1099511627776), ((-319246241179 : Rat) / 549755813888)⟩, ⟨((177229534933 : Rat) / 274877906944), ((708918139733 : Rat) / 1099511627776)⟩, ⟨((845571011347 : Rat) / 549755813888), ((211392752837 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G035082P02AtU_exact : edge q11EdgeS000G035082P02U q11EdgeS000G035082Y = q11EdgeS000G035082P02 := by
  refine q11Edge082_exact q11EdgeS000G035082P02U q11EdgeS000G035082Y q11EdgeS000G035082P02LogArgument q11EdgeS000G035082P02AtanArgument q11EdgeS000G035082P02LogValue q11EdgeS000G035082P02AtanValue q11EdgeS000G035082P02
    q11EdgeS000G035082P02LogArgument_exact q11EdgeS000G035082P02AtanArgument_exact q11EdgeS000G035082P02LogValue_exact q11EdgeS000G035082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P02U = N3.frac (95295886057525023629) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (95295886057525023629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95295886057525023629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P02LogValue.lo = N3.frac (177229534933) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G035082P02LogValue.hi = N3.frac (708918139733) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177229534933 : Int) * (274877906944 : Int) = (177229534933 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) = N3.frac (177229534933) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708918139733 : Int) * (1099511627776 : Int) = (708918139733 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) = N3.frac (708918139733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P02AtanValue.lo = N3.frac (845571011347) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082P02AtanValue.hi = N3.frac (211392752837) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177229534933 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97648372011 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97648372011) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (809064101976326698025615360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (95295886057525023629 : Int) * (-97648372011 : Int) * (809064101976326698025615360000 : Int) = (-547381654874298332545068073407 : Int) * 50037086961665605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) - (1 : Rat))) = N3.frac (-547381654874298332545068073407) (809064101976326698025615360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (845571011347 : Int) * (85963060834984711665221632 : Int) = (8240076042500568709484375 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.lo) = N3.frac (8240076042500568709484375) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (809064101976326698025615360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13754089733597553866435461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-547381654874298332545068073407 : Int) * 85963060834984711665221632 + (8240076042500568709484375 : Int) * 809064101976326698025615360000) * (13754089733597553866435461120000 : Int) = (-7987075966062980659748657247919 : Int) * 809064101976326698025615360000 * 85963060834984711665221632 := rfl
  have hBridge57 : ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.lo)) = N3.frac (-7987075966062980659748657247919) (13754089733597553866435461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708918139733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390593488043 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390593488043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (95295886057525023629 : Int) * (-390593488043 : Int) * (55016358934390215465741844480000 : Int) = (-37221952531356990727007103968047 : Int) * 50037086961665605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) - (1 : Rat))) = N3.frac (-37221952531356990727007103968047) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (211392752837 : Int) * (21490765208746177916305408 : Int) = (2060019010627578423390625 : Int) * 10007417392333121 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.hi) = N3.frac (2060019010627578423390625) (21490765208746177916305408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37221952531356990727007103968047 : Int) * 21490765208746177916305408 + (2060019010627578423390625 : Int) * 55016358934390215465741844480000) * (55016358934390215465741844480000 : Int) = (-31948303864150389963127103968047 : Int) * 55016358934390215465741844480000 * 21490765208746177916305408 := rfl
  have hBridge77 : ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.hi)) = N3.frac (-31948303864150389963127103968047) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13754089733597553866435461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-638492482361 : Int) * 13754089733597553866435461120000 ≤ (-7987075966062980659748657247919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171751803138475416781225721856 rfl
  have hInt80 : (-7987075966062980659748657247919 : Int) * 1099511627776 < ((-638492482361 : Int)+1) * 13754089733597553866435461120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9582337930459078449654235398143 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.lo))) = N3.frac (-638492482361) 1099511627776 := root129_rdn_cert (-638492482361 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55016358934390215465741844480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-638492482358 : Int)-1) * 55016358934390215465741844480000 < (-31948303864150389963127103968047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18290647059328902402375866646527 rfl
  have hInt84 : (-31948303864150389963127103968047 : Int) * 1099511627776 ≤ (-638492482358 : Int) * 55016358934390215465741844480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36725711875061313063365977833472 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.hi))) = N3.frac (-638492482358) 1099511627776 := root129_rup_cert (-638492482358 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P02.g.lo = N3.frac (-638492482361) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-638492482361 : Int) * 1099511627776 = (-638492482361 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.lo))) = q11EdgeS000G035082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P02.g.hi = N3.frac (-319246241179) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-638492482358 : Int) * 549755813888 = (-319246241179 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P02AtanValue.hi))) = q11EdgeS000G035082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P02.l.lo = N3.frac (177229534933) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177229534933 : Int) * 274877906944 = (177229534933 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.lo) = q11EdgeS000G035082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P02.l.hi = N3.frac (708918139733) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708918139733 : Int) * 1099511627776 = (708918139733 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P02LogValue.hi) = q11EdgeS000G035082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P02.a.lo = N3.frac (845571011347) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845571011347 : Int) * 549755813888 = (845571011347 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082P02AtanValue.lo = q11EdgeS000G035082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P02.a.hi = N3.frac (211392752837) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211392752837 : Int) * 137438953472 = (211392752837 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G035082P02AtanValue.hi = q11EdgeS000G035082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P02_exact : edge (q11EdgeS000G035082X - pinnedEdge 2) q11EdgeS000G035082Y = q11EdgeS000G035082P02 := by
  rw [q11EdgeS000G035082P02U_exact]
  exact q11EdgeS000G035082P02AtU_exact

end Li2Lean.P0.Q11Data
end
