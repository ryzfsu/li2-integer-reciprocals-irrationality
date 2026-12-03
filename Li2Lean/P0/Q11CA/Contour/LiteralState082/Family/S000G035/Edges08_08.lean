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
def q11EdgeS000G035082P08U : Rat := ((57768070836275819879 : Rat) / 50037086961665605000)
def q11EdgeS000G035082P08LogArgument : Rat := ((3346874394928510862537173974293651574641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082P08AtanArgument : Rat := ((57768070836275819879 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082P08U_exact : q11EdgeS000G035082X - pinnedEdge 8 = q11EdgeS000G035082P08U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (40 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (57768070836275819879 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 8) = N3.frac (57768070836275819879) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P08U = N3.frac (57768070836275819879) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57768070836275819879 : Int) * 50037086961665605000 = (57768070836275819879 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 8) = q11EdgeS000G035082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P08LogArgument_exact : q11EdgeS000G035082P08U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P08LogArgument := by
  have hBridge1 : q11EdgeS000G035082P08U = N3.frac (57768070836275819879) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57768070836275819879 : Int) * (57768070836275819879 : Int) * (2503710071609286086054795840016025000000 : Int) = (3337150008144980903512173974293651574641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082P08U * q11EdgeS000G035082P08U) = N3.frac (3337150008144980903512173974293651574641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08U ^ 2) = (q11EdgeS000G035082P08U * q11EdgeS000G035082P08U) := pow_two q11EdgeS000G035082P08U
  have hBridge8 : (q11EdgeS000G035082P08U ^ 2) = N3.frac (3337150008144980903512173974293651574641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3337150008144980903512173974293651574641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P08U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P08LogArgument = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 = (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P08U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P08AtanArgument_exact : q11EdgeS000G035082P08U / q11EdgeS000G035082Y = q11EdgeS000G035082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P08U = N3.frac (57768070836275819879) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57768070836275819879 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (57768070836275819879 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P08U / q11EdgeS000G035082Y) = N3.frac (57768070836275819879) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P08AtanArgument = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57768070836275819879 : Int) * 3118394905000000000 = (57768070836275819879 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P08U / q11EdgeS000G035082Y) = q11EdgeS000G035082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P08LogK : Int := 1
def q11EdgeS000G035082P08LogDown : Rat := ((367447428883 : Rat) / 549755813888)
def q11EdgeS000G035082P08LogUp : Rat := ((734894857767 : Rat) / 1099511627776)
def q11EdgeS000G035082P08LogY : Rat := ((-182308385005 : Rat) / 917203242771)
theorem q11EdgeS000G035082P08LogK_exact : logRed q11EdgeS000G035082P08LogArgument = q11EdgeS000G035082P08LogK := by
  have hBridge1 : q11EdgeS000G035082P08LogArgument = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-338533964659265676595389211547739029039 : Int) * 3346874394928510862537173974293651574641 + (452540679921242746686346283184662824751 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P08LogArgument.num = (3346874394928510862537173974293651574641 : Int) ∧ q11EdgeS000G035082P08LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-338533964659265676595389211547739029039) (452540679921242746686346283184662824751) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3346874394928510862537173974293651574641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3346874394928510862537173974293651574641 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3346874394928510862537173974293651574641 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3346874394928510862537173974293651574641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P08LogArgument / pow2z (1 : Int)) = N3.frac (3346874394928510862537173974293651574641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5007420143218572172109591680032050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007420143218572172109591680032049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3346874394928510862537173974293651574641 : Int) * 3 ≤ (4 : Int) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9989057388088756100826844797247245276077 rfl
  have hBridge42 : (q11EdgeS000G035082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5007420143218572172109591680032050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007420143218572172109591680032049999999 rfl
  have hInt45 : (2 : Int) * 5007420143218572172109591680032050000000 ≤ (3346874394928510862537173974293651574641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25782898348388243392338562816854723923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3346874394928510862537173974293651574641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G035082P08LogDown_exact : rdn (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK) = q11EdgeS000G035082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogArgument = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3346874394928510862537173974293651574641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK) = N3.frac (3346874394928510862537173974293651574641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5007420143218572172109591680032050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734894857766 : Int) * 5007420143218572172109591680032050000000 ≤ (3346874394928510862537173974293651574641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4446111747861883925025655585111172828416 rfl
  have hInt18 : (3346874394928510862537173974293651574641 : Int) * 1099511627776 < ((734894857766 : Int)+1) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561308395356688247083936094920877171583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK)) = N3.frac (734894857766) 1099511627776 := root129_rdn_cert (734894857766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P08LogDown = N3.frac (367447428883) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734894857766 : Int) * 549755813888 = (367447428883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK)) = q11EdgeS000G035082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P08LogUp_exact : rup (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK) = q11EdgeS000G035082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G035082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogArgument = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5007420143218572172109591680032050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3346874394928510862537173974293651574641 : Int) * 1 * (5007420143218572172109591680032050000000 : Int) = (3346874394928510862537173974293651574641 : Int) * 2503710071609286086054795840016025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK) = N3.frac (3346874394928510862537173974293651574641) (5007420143218572172109591680032050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5007420143218572172109591680032050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734894857767 : Int)-1) * 5007420143218572172109591680032050000000 < (3346874394928510862537173974293651574641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4446111747861883925025655585111172828415 rfl
  have hInt18 : (3346874394928510862537173974293651574641 : Int) * 1099511627776 ≤ (734894857767 : Int) * 5007420143218572172109591680032050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561308395356688247083936094920877171584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK)) = N3.frac (734894857767) 1099511627776 := root129_rup_cert (734894857767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P08LogUp = N3.frac (734894857767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734894857767 : Int) * 1099511627776 = (734894857767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P08LogArgument / pow2z q11EdgeS000G035082P08LogK)) = q11EdgeS000G035082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P08LogY_exact : logCoordinate q11EdgeS000G035082P08LogDown = q11EdgeS000G035082P08LogY := by
  have hBridge1 : q11EdgeS000G035082P08LogDown = N3.frac (367447428883) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367447428883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182308385005 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P08LogDown - (1 : Rat)) = N3.frac (-182308385005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367447428883 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917203242771 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P08LogDown + (1 : Rat)) = N3.frac (917203242771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182308385005 : Int) * 549755813888 * (917203242771 : Int) = (-182308385005 : Int) * 549755813888 * (917203242771 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P08LogDown - (1 : Rat)) / (q11EdgeS000G035082P08LogDown + (1 : Rat))) = N3.frac (-182308385005) (917203242771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P08LogDown = ((q11EdgeS000G035082P08LogDown - (1 : Rat)) / (q11EdgeS000G035082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P08LogDown = N3.frac (-182308385005) (917203242771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt23 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182308385005 : Int) * 917203242771 = (-182308385005 : Int) * 917203242771 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P08LogDown = q11EdgeS000G035082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P08LogH0 : Rat := ((32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452 : Rat) / 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477)
def q11EdgeS000G035082P08LogH1 : Rat := ((13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559 : Rat) / 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797)
def q11EdgeS000G035082P08LogH2 : Rat := ((47178933189216089530791224243402036892573590830023789588590194647358628192 : Rat) / 229220902729606140098859349175983017281184100321750944075344881749875646585)
def q11EdgeS000G035082P08LogH3 : Rat := ((8031885294318581944728335740716333729339734253991 : Rat) / 54494547559277654797454058088634680266828103787037)
def q11EdgeS000G035082P08LogH4 : Rat := ((1061445199914911042332564 : Rat) / 9253879674046017601342851)
def q11EdgeS000G035082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P08LogP1 : Rat := ((33236347243131308850025 : Rat) / 841261788549637963758441)
def q11EdgeS000G035082P08LogP2 : Rat := ((1104654778066002154120037060476244887942500625 : Rat) / 707721396873735776590312442709541302166598750481)
def q11EdgeS000G035082P08LogP3 : Rat := ((36714689787585798515702023182424140930582091685310541620391593765625 : Rat) / 595378968128847117139894413444111733197880780056495958637259433116560121)
def q11EdgeS000G035082P08LogP4 : Rat := ((1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625 : Rat) / 500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361)
def q11EdgeS000G035082P08LogP5 : Rat := ((40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625 : Rat) / 421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201)
def q11EdgeS000G035082P08LogP6 : Rat := ((1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625 : Rat) / 354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641)
theorem q11EdgeS000G035082P08LogH6_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 6 0 = q11EdgeS000G035082P08LogH6 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P08LogH5_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 5 1 = q11EdgeS000G035082P08LogH5 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841261788549637963758441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH6)) = q11EdgeS000G035082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 5 0 q11EdgeS000G035082P08LogH6 q11EdgeS000G035082P08LogH5 q11EdgeS000G035082P08LogH6_exact hBridge32
theorem q11EdgeS000G035082P08LogH4_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 4 2 = q11EdgeS000G035082P08LogH4 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH4 = N3.frac (1061445199914911042332564) (9253879674046017601342851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (1 : Int) * (9253879674046017601342851 : Int) = (33236347243131308850025 : Int) * 841261788549637963758441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH5) = N3.frac (33236347243131308850025) (9253879674046017601342851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9253879674046017601342851 + (33236347243131308850025 : Int) * 9) * (9253879674046017601342851 : Int) = (1061445199914911042332564 : Int) * 9 * 9253879674046017601342851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH5)) = N3.frac (1061445199914911042332564) (9253879674046017601342851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1061445199914911042332564 : Int) * 9253879674046017601342851 = (1061445199914911042332564 : Int) * 9253879674046017601342851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH5)) = q11EdgeS000G035082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 4 1 q11EdgeS000G035082P08LogH5 q11EdgeS000G035082P08LogH4 q11EdgeS000G035082P08LogH5_exact hBridge32
theorem q11EdgeS000G035082P08LogH3_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 3 3 = q11EdgeS000G035082P08LogH3 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH3 = N3.frac (8031885294318581944728335740716333729339734253991) (54494547559277654797454058088634680266828103787037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH4 = N3.frac (1061445199914911042332564) (9253879674046017601342851) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9253879674046017601342851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7784935365611093542493436869804954323832586255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (1061445199914911042332564 : Int) * (7784935365611093542493436869804954323832586255291 : Int) = (35278561243926914604985552987339915072449714100 : Int) * 841261788549637963758441 * 9253879674046017601342851 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH4) = N3.frac (35278561243926914604985552987339915072449714100) (7784935365611093542493436869804954323832586255291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7784935365611093542493436869804954323832586255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54494547559277654797454058088634680266828103787037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7784935365611093542493436869804954323832586255291 + (35278561243926914604985552987339915072449714100 : Int) * 7) * (54494547559277654797454058088634680266828103787037 : Int) = (8031885294318581944728335740716333729339734253991 : Int) * 7 * 7784935365611093542493436869804954323832586255291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH4)) = N3.frac (8031885294318581944728335740716333729339734253991) (54494547559277654797454058088634680266828103787037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54494547559277654797454058088634680266828103787037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54494547559277654797454058088634680266828103787037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8031885294318581944728335740716333729339734253991 : Int) * 54494547559277654797454058088634680266828103787037 = (8031885294318581944728335740716333729339734253991 : Int) * 54494547559277654797454058088634680266828103787037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH4)) = q11EdgeS000G035082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 3 2 q11EdgeS000G035082P08LogH4 q11EdgeS000G035082P08LogH3 q11EdgeS000G035082P08LogH4_exact hBridge32
theorem q11EdgeS000G035082P08LogH2_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 2 4 = q11EdgeS000G035082P08LogH2 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH2 = N3.frac (47178933189216089530791224243402036892573590830023789588590194647358628192) (229220902729606140098859349175983017281184100321750944075344881749875646585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH3 = N3.frac (8031885294318581944728335740716333729339734253991) (54494547559277654797454058088634680266828103787037) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54494547559277654797454058088634680266828103787037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45844180545921228019771869835196603456236820064350188815068976349975129317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (8031885294318581944728335740716333729339734253991 : Int) * (45844180545921228019771869835196603456236820064350188815068976349975129317 : Int) = (266950528658972302203870881641086687267354153134720154704243659476699775 : Int) * 841261788549637963758441 * 54494547559277654797454058088634680266828103787037 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH3) = N3.frac (266950528658972302203870881641086687267354153134720154704243659476699775) (45844180545921228019771869835196603456236820064350188815068976349975129317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45844180545921228019771869835196603456236820064350188815068976349975129317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229220902729606140098859349175983017281184100321750944075344881749875646585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45844180545921228019771869835196603456236820064350188815068976349975129317 + (266950528658972302203870881641086687267354153134720154704243659476699775 : Int) * 5) * (229220902729606140098859349175983017281184100321750944075344881749875646585 : Int) = (47178933189216089530791224243402036892573590830023789588590194647358628192 : Int) * 5 * 45844180545921228019771869835196603456236820064350188815068976349975129317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH3)) = N3.frac (47178933189216089530791224243402036892573590830023789588590194647358628192) (229220902729606140098859349175983017281184100321750944075344881749875646585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229220902729606140098859349175983017281184100321750944075344881749875646585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229220902729606140098859349175983017281184100321750944075344881749875646585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47178933189216089530791224243402036892573590830023789588590194647358628192 : Int) * 229220902729606140098859349175983017281184100321750944075344881749875646585 = (47178933189216089530791224243402036892573590830023789588590194647358628192 : Int) * 229220902729606140098859349175983017281184100321750944075344881749875646585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH3)) = q11EdgeS000G035082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 2 3 q11EdgeS000G035082P08LogH3 q11EdgeS000G035082P08LogH2 q11EdgeS000G035082P08LogH3_exact hBridge32
theorem q11EdgeS000G035082P08LogH1_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 1 5 = q11EdgeS000G035082P08LogH1 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH1 = N3.frac (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559) (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH2 = N3.frac (47178933189216089530791224243402036892573590830023789588590194647358628192) (229220902729606140098859349175983017281184100321750944075344881749875646585) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229220902729606140098859349175983017281184100321750944075344881749875646585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (47178933189216089530791224243402036892573590830023789588590194647358628192 : Int) * (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) = (313611081207455677214087267987661137459767114983235544678345425835768329132315369305530612980960 : Int) * 841261788549637963758441 * 229220902729606140098859349175983017281184100321750944075344881749875646585 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH2) = N3.frac (313611081207455677214087267987661137459767114983235544678345425835768329132315369305530612980960) (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 + (313611081207455677214087267987661137459767114983235544678345425835768329132315369305530612980960 : Int) * 3) * (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) = (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559 : Int) * 3 * 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH2)) = N3.frac (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559) (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559 : Int) * 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 = (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559 : Int) * 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH2)) = q11EdgeS000G035082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 1 4 q11EdgeS000G035082P08LogH2 q11EdgeS000G035082P08LogH1 q11EdgeS000G035082P08LogH2_exact hBridge32
theorem q11EdgeS000G035082P08LogH0_exact : hsum (q11EdgeS000G035082P08LogY ^ 2) 0 6 = q11EdgeS000G035082P08LogH0 := by
  have hBridge1 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt2 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge6 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge8 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P08LogH0 = N3.frac (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452) (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P08LogH1 = N3.frac (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559) (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797) := rfl
  have hInt19 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33236347243131308850025 : Int) * (13169263521425525822715240746099573242987490633866778027485413803474271150910939858075180054752559 : Int) * (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) = (437698215334400987456301566290169494443455211379086357613701316231657283317008720784976970643459591969829212058215963975 : Int) * 841261788549637963758441 * 38566957320654210436503460434335736316583170556650627448421205132915508465335873466308948325314797 := rfl
  have hBridge23 : ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH1) = N3.frac (437698215334400987456301566290169494443455211379086357613701316231657283317008720784976970643459591969829212058215963975) (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 + (437698215334400987456301566290169494443455211379086357613701316231657283317008720784976970643459591969829212058215963975 : Int) * 1) * (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) = (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452 : Int) * 1 * 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH1)) = N3.frac (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452) (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452 : Int) * 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 = (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452 : Int) * 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P08LogY ^ 2) * q11EdgeS000G035082P08LogH1)) = q11EdgeS000G035082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 0 5 q11EdgeS000G035082P08LogH1 q11EdgeS000G035082P08LogH0 q11EdgeS000G035082P08LogH1_exact hBridge32
theorem q11EdgeS000G035082P08LogP0_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P08LogP0 := by
  have hBridge1 : q11EdgeS000G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P08LogP1_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P08LogP1 := by
  have hBridge1 : q11EdgeS000G035082P08LogP1 = N3.frac (33236347243131308850025) (841261788549637963758441) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33236347243131308850025 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 1 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP0 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33236347243131308850025 : Int) * 841261788549637963758441 = (33236347243131308850025 : Int) * 841261788549637963758441 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP0 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 0 q11EdgeS000G035082P08LogP0 q11EdgeS000G035082P08LogP1 q11EdgeS000G035082P08LogP0_exact hBridge19
theorem q11EdgeS000G035082P08LogP2_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P08LogP2 := by
  have hBridge1 : q11EdgeS000G035082P08LogP2 = N3.frac (1104654778066002154120037060476244887942500625) (707721396873735776590312442709541302166598750481) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP1 = N3.frac (33236347243131308850025) (841261788549637963758441) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707721396873735776590312442709541302166598750481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33236347243131308850025 : Int) * (33236347243131308850025 : Int) * (707721396873735776590312442709541302166598750481 : Int) = (1104654778066002154120037060476244887942500625 : Int) * 841261788549637963758441 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP1 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (1104654778066002154120037060476244887942500625) (707721396873735776590312442709541302166598750481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707721396873735776590312442709541302166598750481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707721396873735776590312442709541302166598750481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104654778066002154120037060476244887942500625 : Int) * 707721396873735776590312442709541302166598750481 = (1104654778066002154120037060476244887942500625 : Int) * 707721396873735776590312442709541302166598750481 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP1 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 1 q11EdgeS000G035082P08LogP1 q11EdgeS000G035082P08LogP2 q11EdgeS000G035082P08LogP1_exact hBridge19
theorem q11EdgeS000G035082P08LogP3_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P08LogP3 := by
  have hBridge1 : q11EdgeS000G035082P08LogP3 = N3.frac (36714689787585798515702023182424140930582091685310541620391593765625) (595378968128847117139894413444111733197880780056495958637259433116560121) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP2 = N3.frac (1104654778066002154120037060476244887942500625) (707721396873735776590312442709541302166598750481) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (707721396873735776590312442709541302166598750481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595378968128847117139894413444111733197880780056495958637259433116560121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1104654778066002154120037060476244887942500625 : Int) * (33236347243131308850025 : Int) * (595378968128847117139894413444111733197880780056495958637259433116560121 : Int) = (36714689787585798515702023182424140930582091685310541620391593765625 : Int) * 707721396873735776590312442709541302166598750481 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP2 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (36714689787585798515702023182424140930582091685310541620391593765625) (595378968128847117139894413444111733197880780056495958637259433116560121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595378968128847117139894413444111733197880780056495958637259433116560121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595378968128847117139894413444111733197880780056495958637259433116560121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36714689787585798515702023182424140930582091685310541620391593765625 : Int) * 595378968128847117139894413444111733197880780056495958637259433116560121 = (36714689787585798515702023182424140930582091685310541620391593765625 : Int) * 595378968128847117139894413444111733197880780056495958637259433116560121 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP2 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 2 q11EdgeS000G035082P08LogP2 q11EdgeS000G035082P08LogP3 q11EdgeS000G035082P08LogP2_exact hBridge19
theorem q11EdgeS000G035082P08LogP4_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P08LogP4 := by
  have hBridge1 : q11EdgeS000G035082P08LogP4 = N3.frac (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625) (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP3 = N3.frac (36714689787585798515702023182424140930582091685310541620391593765625) (595378968128847117139894413444111733197880780056495958637259433116560121) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (595378968128847117139894413444111733197880780056495958637259433116560121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36714689787585798515702023182424140930582091685310541620391593765625 : Int) * (33236347243131308850025 : Int) * (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 : Int) = (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625 : Int) * 595378968128847117139894413444111733197880780056495958637259433116560121 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP3 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625) (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625 : Int) * 500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 = (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625 : Int) * 500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP3 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 3 q11EdgeS000G035082P08LogP3 q11EdgeS000G035082P08LogP4 q11EdgeS000G035082P08LogP3_exact hBridge19
theorem q11EdgeS000G035082P08LogP5_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P08LogP5 := by
  have hBridge1 : q11EdgeS000G035082P08LogP5 = N3.frac (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625) (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP4 = N3.frac (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625) (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220262178704048473818338933132802867044445562107637511396796141437689977189416178125390625 : Int) * (33236347243131308850025 : Int) * (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 : Int) = (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625 : Int) * 500869575592911823850694291355009562553028189047410746083392274453448161887478876185830497731361 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP4 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625) (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625 : Int) * 421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 = (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625 : Int) * 421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP4 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 4 q11EdgeS000G035082P08LogP4 q11EdgeS000G035082P08LogP5 q11EdgeS000G035082P08LogP4_exact hBridge19
theorem q11EdgeS000G035082P08LogP6_exact : (q11EdgeS000G035082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P08LogP6 := by
  have hBridge1 : q11EdgeS000G035082P08LogP6 = N3.frac (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625) (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641) := rfl
  have hBridge2 : q11EdgeS000G035082P08LogP5 = N3.frac (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625) (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201) := rfl
  have hBridge3 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hInt4 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge8 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge10 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge9.trans hBridge8
  have hInt11 : (421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40557057499067706029145136532976936329020507531696392388480355111396671462449725601714634327467572478222666015625 : Int) * (33236347243131308850025 : Int) * (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 : Int) = (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625 : Int) * 421362434993391094696418718468882350379698733969179081962407587542987734965538240246998186848825149103066849787514168201 * 841261788549637963758441 := rfl
  have hBridge15 : (q11EdgeS000G035082P08LogP5 * (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625) (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625 : Int) * 354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 = (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625 : Int) * 354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 := rfl
  have hBridge19 : (q11EdgeS000G035082P08LogP5 * (q11EdgeS000G035082P08LogY ^ 2)) = q11EdgeS000G035082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08LogY ^ 2) 5 q11EdgeS000G035082P08LogP5 q11EdgeS000G035082P08LogP6 q11EdgeS000G035082P08LogP5_exact hBridge19
def q11EdgeS000G035082P08LogPositive : QI := ⟨((319136803557 : Rat) / 1099511627776), ((319136807021 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P08LogPositive_exact : logPos q11EdgeS000G035082P08LogArgument q11EdgeS000G035082P08LogK = q11EdgeS000G035082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P08LogArgument q11EdgeS000G035082P08LogK q11EdgeS000G035082P08LogDown q11EdgeS000G035082P08LogUp q11EdgeS000G035082P08LogY q11EdgeS000G035082P08LogH0 q11EdgeS000G035082P08LogP6 q11EdgeS000G035082P08LogPositive
    q11EdgeS000G035082P08LogDown_exact q11EdgeS000G035082P08LogUp_exact q11EdgeS000G035082P08LogY_exact q11EdgeS000G035082P08LogH0_exact q11EdgeS000G035082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08LogDown = N3.frac (367447428883) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082P08LogUp = N3.frac (734894857767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P08LogY = N3.frac (-182308385005) (917203242771) := rfl
  have hBridge7 : q11EdgeS000G035082P08LogH0 = N3.frac (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452) (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477) := rfl
  have hBridge8 : q11EdgeS000G035082P08LogP6 = N3.frac (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625) (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367447428883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367447428882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917203242771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917203242770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182308385005 : Int) * 1 < (0 : Int) * 917203242771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182308385004 rfl
  have hBridge16 : q11EdgeS000G035082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P08LogY) = N3.frac (182308385005) (917203242771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182308385005) (917203242771))
  have hInt18 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182308385005 : Int) * (32882605709825515279080542888394110473680257727005875668719085557041712875663453219803837358002996072905976645696806915452 : Int) * (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) = (-5994774741714481350871125635301768238410203344962613367310000884924695479781118524403804871639212226002845839489231951641369699597260 : Int) * 917203242771 * 32444907494491114291624241322103940979236802515626789311105384240810055592346444499018860387359536480936147433638590951477 := rfl
  have hBridge22 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0) = N3.frac (-5994774741714481350871125635301768238410203344962613367310000884924695479781118524403804871639212226002845839489231951641369699597260) (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5994774741714481350871125635301768238410203344962613367310000884924695479781118524403804871639212226002845839489231951641369699597260 : Int) * (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) = (-11989549483428962701742251270603536476820406689925226734620001769849390959562237048807609743278424452005691678978463903282739399194520 : Int) * 1 * 29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) = N3.frac (-11989549483428962701742251270603536476820406689925226734620001769849390959562237048807609743278424452005691678978463903282739399194520) (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325126642795892765806228954064010788974140333747595967267757643451774182411986433520509097922964173105963537545848512305284798006695631509618460612115330211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182308385005 : Int) * (1347968446198656926932712819242968383353594103390769454152544140088302237927348843230001711140617961510231739381121521302276367431640625 : Int) * (325126642795892765806228954064010788974140333747595967267757643451774182411986433520509097922964173105963537545848512305284798006695631509618460612115330211 : Int) = (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 917203242771 * 354476115690170751281652474605902811509021319043855418780721138763526289874701145056696730564163219389267810063762324497021398251329047807534641 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) = N3.frac (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125) (325126642795892765806228954064010788974140333747595967267757643451774182411986433520509097922964173105963537545848512305284798006695631509618460612115330211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917203242771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182308385005 : Int) * (-182308385005 : Int) * (841261788549637963758441 : Int) = (33236347243131308850025 : Int) * 917203242771 * 917203242771 := rfl
  have hBridge37 : (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) = N3.frac (33236347243131308850025) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P08LogY ^ 2) = (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogY) := pow_two q11EdgeS000G035082P08LogY
  have hBridge39 : (q11EdgeS000G035082P08LogY ^ 2) = N3.frac (33236347243131308850025) (841261788549637963758441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841261788549637963758441 - (33236347243131308850025 : Int) * 1) * (841261788549637963758441 : Int) = (808025441306506654908416 : Int) * 1 * 841261788549637963758441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2)) = N3.frac (808025441306506654908416) (841261788549637963758441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325126642795892765806228954064010788974140333747595967267757643451774182411986433520509097922964173105963537545848512305284798006695631509618460612115330211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841261788549637963758441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312281625769043450095926469428053196220861882091937792934911536570205767384385559297682143237525213929244213063385352901198244021655904771430220095538855936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808025441306506654908416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 841261788549637963758441 * (312281625769043450095926469428053196220861882091937792934911536570205767384385559297682143237525213929244213063385352901198244021655904771430220095538855936 : Int) = (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 325126642795892765806228954064010788974140333747595967267757643451774182411986433520509097922964173105963537545848512305284798006695631509618460612115330211 * (808025441306506654908416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))) = N3.frac (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125) (312281625769043450095926469428053196220861882091937792934911536570205767384385559297682143237525213929244213063385352901198244021655904771430220095538855936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312281625769043450095926469428053196220861882091937792934911536570205767384385559297682143237525213929244213063385352901198244021655904771430220095538855936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * (156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 : Int) = (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 1 * 312281625769043450095926469428053196220861882091937792934911536570205767384385559297682143237525213929244213063385352901198244021655904771430220095538855936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2)))) = N3.frac (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125) (156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G035082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G035082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G035082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734894857767 : Int) * 549755813888 - (367447428883 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734894857766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367447428883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734894857766 : Int) = (1 : Int) * 1099511627776 * (367447428883 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) / q11EdgeS000G035082P08LogDown) = N3.frac (1) (734894857766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11989549483428962701742251270603536476820406689925226734620001769849390959562237048807609743278424452005691678978463903282739399194520 : Int) * 156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 - (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767) * (12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536 : Int) = (-4843930525129381428377867152286582946676857480573116544983487476913435961537998246353432565787268551898690848159503686332128036552586292275757227457394305785 : Int) * 29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 * 156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) = N3.frac (-4843930525129381428377867152286582946676857480573116544983487476913435961537998246353432565787268551898690848159503686332128036552586292275757227457394305785) (12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4843930525129381428377867152286582946676857480573116544983487476913435961537998246353432565787268551898690848159503686332128036552586292275757227457394305785 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536) * (5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000 : Int) = (1664003810837947434469853989033632398076352026520579024106262433771719229865628041156455719347031899080976301319095657215018304390007256378766726452118865249726626412650931 : Int) * 12022842592108172828693169072980048054503182460539605027994094157952922044298844032960762514644720736275902202940336086696132394833752333700063473678245953536 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogK : Rat) * L2.lo)) = N3.frac (1664003810837947434469853989033632398076352026520579024106262433771719229865628041156455719347031899080976301319095657215018304390007256378766726452118865249726626412650931) (5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11989549483428962701742251270603536476820406689925226734620001769849390959562237048807609743278424452005691678978463903282739399194520 : Int) * 156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 + (245745950464176375749159162379646052671469466851462173610835713091474859088862226130516539721432577020625599189864322734266708976640382081298828125 : Int) * 29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767) * (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) = (-1614643495761501685631568428972023980070455123055606216619437580281578715150289982222883247229240478266024662327720470364340778491837703291046128979124924845 : Int) * 29758574365352370846722936705266390986474788448038221557745059588188942945164942143372273275175084038586108247925065148341922712022767 * 156140812884521725047963234714026598110430941045968896467455768285102883692192779648841071618762606964622106531692676450599122010827952385715110047769427968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) = N3.frac (-1614643495761501685631568428972023980070455123055606216619437580281578715150289982222883247229240478266024662327720470364340778491837703291046128979124924845) (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734894857766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1614643495761501685631568428972023980070455123055606216619437580281578715150289982222883247229240478266024662327720470364340778491837703291046128979124924845 : Int) * 734894857766 + (1 : Int) * 4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512) * (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) = (-1614643495756048369208111473737773789481774711738065591778356289318441981008984692075969397721762459839569119090609902385471273865883657566293172807501328813 : Int) * 4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 * 734894857766 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) / q11EdgeS000G035082P08LogDown)) = N3.frac (-1614643495756048369208111473737773789481774711738065591778356289318441981008984692075969397721762459839569119090609902385471273865883657566293172807501328813) (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1614643495756048369208111473737773789481774711738065591778356289318441981008984692075969397721762459839569119090609902385471273865883657566293172807501328813 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512) * (1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000 : Int) = (554667942963863922573547173575596809697285385060880209488140466519654297811222051310669695441936915339535373952589479387884169299759571296821791226424861618025264343932783 : Int) * 4007614197369390942897723024326682684834394153513201675998031385984307348099614677653587504881573578758634067646778695565377464944584111233354491226081984512 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) / q11EdgeS000G035082P08LogDown)) + ((q11EdgeS000G035082P08LogK : Rat) * L2.hi)) = N3.frac (554667942963863922573547173575596809697285385060880209488140466519654297811222051310669695441936915339535373952589479387884169299759571296821791226424861618025264343932783) (1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319136803557 : Int) * 5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000 ≤ (1664003810837947434469853989033632398076352026520579024106262433771719229865628041156455719347031899080976301319095657215018304390007256378766726452118865249726626412650931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5373212641698336235364276032171614882982619104642073621097452074434440713014450562505552824080386249198726533522131824170893003684065054895453565980347745982860623091859456 rfl
  have hInt115 : (1664003810837947434469853989033632398076352026520579024106262433771719229865628041156455719347031899080976301319095657215018304390007256378766726452118865249726626412650931 : Int) * 1099511627776 < ((319136803557 : Int)+1) * 5732938095144354261728844200601600672961798887510111345288321570373974821233198181610471017191276901376677609892051738117281148354412237978011833991168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359725453446018026364568168429985789979179782868037724190869495939534108218747619104918193110890652177951076369919913946388144670347183082558268010820254017139376908140543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogK : Rat) * L2.lo))) = N3.frac (319136803557) 1099511627776 := root129_rdn_cert (319136803557 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319136807021 : Int)-1) * 1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000 < (554667942963863922573547173575596809697285385060880209488140466519654297811222051310669695441936915339535373952589479387884169299759571296821791226424861618025264343932783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800152432777042824748728464230841071581654426985315022313609231798309429034963837146345845266064503186343338934812422831529336299429037515882182457383541490226945859780607 rfl
  have hInt119 : (554667942963863922573547173575596809697285385060880209488140466519654297811222051310669695441936915339535373952589479387884169299759571296821791226424861618025264343932783 : Int) * 1099511627776 ≤ (319136807021 : Int) * 1910979365048118087242948066867200224320599629170037115096107190124658273744399393870157005730425633792225869964017246039093716118137412659337277997056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1110826932271075262494219602636359152738945202184722092782497958326348844709435556723811160464361130605882531029204823207564379818708375143455095539672458509773054140219392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) / q11EdgeS000G035082P08LogDown)) + ((q11EdgeS000G035082P08LogK : Rat) * L2.hi))) = N3.frac (319136807021) 1099511627776 := root129_rup_cert (319136807021 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P08LogPositive.lo = N3.frac (319136803557) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082P08LogPositive.hi = N3.frac (319136807021) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319136803557 : Int) * 1099511627776 = (319136803557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogK : Rat) * L2.lo))) = q11EdgeS000G035082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319136807021 : Int) * 1099511627776 = (319136807021 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P08LogY * q11EdgeS000G035082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P08LogY) * q11EdgeS000G035082P08LogP6) / ((1 : Rat) - (q11EdgeS000G035082P08LogY ^ 2))))) + ((q11EdgeS000G035082P08LogUp - q11EdgeS000G035082P08LogDown) / q11EdgeS000G035082P08LogDown)) + ((q11EdgeS000G035082P08LogK : Rat) * L2.hi))) = q11EdgeS000G035082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P08LogValue : QI := ⟨((319136803557 : Rat) / 1099511627776), ((319136807021 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P08LogValue_exact : logI q11EdgeS000G035082P08LogArgument = q11EdgeS000G035082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P08LogArgument q11EdgeS000G035082P08LogK q11EdgeS000G035082P08LogPositive q11EdgeS000G035082P08LogValue q11EdgeS000G035082P08LogK_exact q11EdgeS000G035082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08LogArgument = N3.frac (3346874394928510862537173974293651574641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (3346874394928510862537173974293651574641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3346874394928510862537173974293651574640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P08LogPositive.lo = N3.frac (319136803557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P08LogPositive.hi = N3.frac (319136807021) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P08LogValue.lo = N3.frac (319136803557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P08LogValue.hi = N3.frac (319136807021) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319136803557 : Int) * 1099511627776 = (319136803557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P08LogPositive.lo = q11EdgeS000G035082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319136807021 : Int) * 1099511627776 = (319136807021 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P08LogPositive.hi = q11EdgeS000G035082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P08AtanMagnitude : Rat := ((57768070836275819879 : Rat) / 3118394905000000000)
def q11EdgeS000G035082P08AtanReduced : Rat := ((3118394905000000000 : Rat) / 57768070836275819879)
def q11EdgeS000G035082P08AtanRatio : Rat := ((3118394905000000000 : Rat) / 57768070836275819879)
def q11EdgeS000G035082P08AtanDown : Rat := ((59353054523 : Rat) / 1099511627776)
def q11EdgeS000G035082P08AtanUp : Rat := ((14838263631 : Rat) / 274877906944)
def q11EdgeS000G035082P08AtanIndex : Nat := 0
theorem q11EdgeS000G035082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P08AtanArgument = q11EdgeS000G035082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P08AtanArgument = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (57768070836275819879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57768070836275819879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P08AtanMagnitude = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57768070836275819879 : Int) * 3118394905000000000 = (57768070836275819879 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082P08AtanArgument = q11EdgeS000G035082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P08AtanMagnitude = q11EdgeS000G035082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P08AtanMagnitude = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (57768070836275819879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54649675931275819878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (57768070836275819879 : Int) = (3118394905000000000 : Int) * 1 * (57768070836275819879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P08AtanMagnitude) = N3.frac (3118394905000000000) (57768070836275819879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P08AtanReduced = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hInt14 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 57768070836275819879 = (3118394905000000000 : Int) * 57768070836275819879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P08AtanMagnitude) = q11EdgeS000G035082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P08AtanIndex_exact : atIdx q11EdgeS000G035082P08AtanReduced = q11EdgeS000G035082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P08AtanReduced = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (57768070836275819879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57768070836275819878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 57768070836275819879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32820911596275819878 rfl
  have hBridge13 : q11EdgeS000G035082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P08AtanIndex]
theorem q11EdgeS000G035082P08AtanRatio_exact : (q11EdgeS000G035082P08AtanReduced - (q11EdgeS000G035082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P08AtanReduced * ((q11EdgeS000G035082P08AtanIndex : Rat) / 4)) = q11EdgeS000G035082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P08AtanReduced = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 57768070836275819879) * (57768070836275819879 : Int) = (3118394905000000000 : Int) * 57768070836275819879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P08AtanReduced - ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (57768070836275819879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57768070836275819879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P08AtanReduced * ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P08AtanReduced * ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (57768070836275819879 : Int) = (3118394905000000000 : Int) * 57768070836275819879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P08AtanReduced - ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P08AtanReduced * ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (57768070836275819879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P08AtanRatio = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hInt35 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (57768070836275819879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 57768070836275819879 = (3118394905000000000 : Int) * 57768070836275819879 := rfl
  have hBridge38 : ((q11EdgeS000G035082P08AtanReduced - ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P08AtanReduced * ((q11EdgeS000G035082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P08AtanDown_exact : rdn q11EdgeS000G035082P08AtanRatio = q11EdgeS000G035082P08AtanDown := by
  have hBridge1 : q11EdgeS000G035082P08AtanRatio = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hInt2 : 0 < (57768070836275819879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59353054523 : Int) * 57768070836275819879 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10929937735185737283 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((59353054523 : Int)+1) * 57768070836275819879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46838133101090082595 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P08AtanRatio) = N3.frac (59353054523) 1099511627776 := root129_rdn_cert (59353054523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59353054523 : Int) * 1099511627776 = (59353054523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P08AtanRatio) = q11EdgeS000G035082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P08AtanUp_exact : rup q11EdgeS000G035082P08AtanRatio = q11EdgeS000G035082P08AtanUp := by
  have hBridge1 : q11EdgeS000G035082P08AtanRatio = N3.frac (3118394905000000000) (57768070836275819879) := rfl
  have hInt2 : 0 < (57768070836275819879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59353054524 : Int)-1) * 57768070836275819879 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10929937735185737282 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (59353054524 : Int) * 57768070836275819879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46838133101090082596 rfl
  have hBridge5 : (rup q11EdgeS000G035082P08AtanRatio) = N3.frac (59353054524) 1099511627776 := root129_rup_cert (59353054524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P08AtanUp = N3.frac (14838263631) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59353054524 : Int) * 274877906944 = (14838263631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P08AtanRatio) = q11EdgeS000G035082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P08AtanH0 : Rat := ((1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G035082P08AtanH1 : Rat := ((351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G035082P08AtanH2 : Rat := ((174554606127447863221327968657015707048139804067852183818369830281262030059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G035082P08AtanH3 : Rat := ((144361517416881903290778359851533216286239703931599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G035082P08AtanH4 : Rat := ((13266478950030029024950175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P08AtanP1 : Rat := ((3522785081210210757529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P08AtanP2 : Rat := ((12410014728397231202021927812278916030185841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P08AtanP3 : Rat := ((43717814742796751717192973490958318683878530978778468067259946889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P08AtanP4 : Rat := ((154008465559036204119184327686528119983421207950939415188246961044914412967896996877281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P08AtanP5 : Rat := ((542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P08AtanP6 : Rat := ((1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P08AtanH6_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 6 0 = q11EdgeS000G035082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P08AtanH5_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 5 1 = q11EdgeS000G035082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3522785081210210757529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH6)) = q11EdgeS000G035082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 5 0 q11EdgeS000G035082P08AtanH6 q11EdgeS000G035082P08AtanH5 q11EdgeS000G035082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1653658a8fd716f4 : q11EdgeS000G035082P08AtanH4 = N3.frac (13266478950030029024950175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanH4_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 4 2 = q11EdgeS000G035082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH4 = N3.frac (13266478950030029024950175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1653658a8fd716f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3522785081210210757529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3522785081210210757529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH5) = N3.frac (-3522785081210210757529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3522785081210210757529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266478950030029024950175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH5)) = N3.frac (13266478950030029024950175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266478950030029024950175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266478950030029024950175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH5)) = q11EdgeS000G035082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 4 1 q11EdgeS000G035082P08AtanH5 q11EdgeS000G035082P08AtanH4 q11EdgeS000G035082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2346e01b02c1d849 : q11EdgeS000G035082P08AtanH3 = N3.frac (144361517416881903290778359851533216286239703931599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanH3_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 3 3 = q11EdgeS000G035082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH3 = N3.frac (144361517416881903290778359851533216286239703931599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2346e01b02c1d849
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH4 = N3.frac (13266478950030029024950175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1653658a8fd716f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3522785081210210757529 : Int) * (13266478950030029024950175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46734954125355087340919798196971808528231117575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH4) = N3.frac (-46734954125355087340919798196971808528231117575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46734954125355087340919798196971808528231117575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144361517416881903290778359851533216286239703931599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH4)) = N3.frac (144361517416881903290778359851533216286239703931599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144361517416881903290778359851533216286239703931599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144361517416881903290778359851533216286239703931599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH4)) = q11EdgeS000G035082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 3 2 q11EdgeS000G035082P08AtanH4 q11EdgeS000G035082P08AtanH3 q11EdgeS000G035082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0021ab68fc79cae2 : q11EdgeS000G035082P08AtanH2 = N3.frac (174554606127447863221327968657015707048139804067852183818369830281262030059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanH2_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 2 4 = q11EdgeS000G035082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH2 = N3.frac (174554606127447863221327968657015707048139804067852183818369830281262030059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0021ab68fc79cae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH3 = N3.frac (144361517416881903290778359851533216286239703931599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2346e01b02c1d849
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3522785081210210757529 : Int) * (144361517416881903290778359851533216286239703931599 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-72650657122437081483696783306645203756220344566818607133836729341465553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH3) = N3.frac (-72650657122437081483696783306645203756220344566818607133836729341465553) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-72650657122437081483696783306645203756220344566818607133836729341465553 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174554606127447863221327968657015707048139804067852183818369830281262030059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH3)) = N3.frac (174554606127447863221327968657015707048139804067852183818369830281262030059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174554606127447863221327968657015707048139804067852183818369830281262030059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174554606127447863221327968657015707048139804067852183818369830281262030059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH3)) = q11EdgeS000G035082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 2 3 q11EdgeS000G035082P08AtanH3 q11EdgeS000G035082P08AtanH2 q11EdgeS000G035082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d499d202839b652 : q11EdgeS000G035082P08AtanH1 = N3.frac (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanH1_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 1 5 = q11EdgeS000G035082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH1 = N3.frac (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d499d202839b652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH2 = N3.frac (174554606127447863221327968657015707048139804067852183818369830281262030059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0021ab68fc79cae2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3522785081210210757529 : Int) * (174554606127447863221327968657015707048139804067852183818369830281262030059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-614918362322297773145649809440178269252599491131533797552023695131788391112922004251846758564211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH2) = N3.frac (-614918362322297773145649809440178269252599491131533797552023695131788391112922004251846758564211) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-614918362322297773145649809440178269252599491131533797552023695131788391112922004251846758564211 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH2)) = N3.frac (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH2)) = q11EdgeS000G035082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 1 4 q11EdgeS000G035082P08AtanH2 q11EdgeS000G035082P08AtanH1 q11EdgeS000G035082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b303f959184cb4e : q11EdgeS000G035082P08AtanH0 = N3.frac (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanH0_exact : hsum (-q11EdgeS000G035082P08AtanDown ^ 2) 0 6 = q11EdgeS000G035082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge8 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (-3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P08AtanH0 = N3.frac (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b303f959184cb4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P08AtanH1 = N3.frac (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d499d202839b652
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3522785081210210757529 : Int) * (351822942564627865822032931708535920640193646697716173243709841595534466362692768749536897585970829 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1239396613294147891307319694627954292457110207650981984992932313117417301259860314935182024658013520611885568366986121541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH1) = N3.frac (-1239396613294147891307319694627954292457110207650981984992932313117417301259860314935182024658013520611885568366986121541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1239396613294147891307319694627954292457110207650981984992932313117417301259860314935182024658013520611885568366986121541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH1)) = N3.frac (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P08AtanDown ^ 2)) * q11EdgeS000G035082P08AtanH1)) = q11EdgeS000G035082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P08AtanDown ^ 2) 0 5 q11EdgeS000G035082P08AtanH1 q11EdgeS000G035082P08AtanH0 q11EdgeS000G035082P08AtanH1_exact hBridge33
theorem q11EdgeS000G035082P08AtanP0_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f578059da4d3ad8b : q11EdgeS000G035082P08AtanP1 = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP1_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP1 = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f578059da4d3ad8b
  have hBridge2 : q11EdgeS000G035082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP0 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3522785081210210757529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3522785081210210757529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP0 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 0 q11EdgeS000G035082P08AtanP0 q11EdgeS000G035082P08AtanP1 q11EdgeS000G035082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_405aaace9b6cb06d : q11EdgeS000G035082P08AtanP2 = N3.frac (12410014728397231202021927812278916030185841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP2_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP2 = N3.frac (12410014728397231202021927812278916030185841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_405aaace9b6cb06d
  have hBridge2 : q11EdgeS000G035082P08AtanP1 = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f578059da4d3ad8b
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3522785081210210757529 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12410014728397231202021927812278916030185841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP1 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (12410014728397231202021927812278916030185841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12410014728397231202021927812278916030185841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12410014728397231202021927812278916030185841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP1 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 1 q11EdgeS000G035082P08AtanP1 q11EdgeS000G035082P08AtanP2 q11EdgeS000G035082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36caa7383ff84466 : q11EdgeS000G035082P08AtanP3 = N3.frac (43717814742796751717192973490958318683878530978778468067259946889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP3_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP3 = N3.frac (43717814742796751717192973490958318683878530978778468067259946889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36caa7383ff84466
  have hBridge2 : q11EdgeS000G035082P08AtanP2 = N3.frac (12410014728397231202021927812278916030185841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_405aaace9b6cb06d
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12410014728397231202021927812278916030185841 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (43717814742796751717192973490958318683878530978778468067259946889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP2 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (43717814742796751717192973490958318683878530978778468067259946889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43717814742796751717192973490958318683878530978778468067259946889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (43717814742796751717192973490958318683878530978778468067259946889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP2 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 2 q11EdgeS000G035082P08AtanP2 q11EdgeS000G035082P08AtanP3 q11EdgeS000G035082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac2ce055880de585 : q11EdgeS000G035082P08AtanP4 = N3.frac (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP4_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP4 = N3.frac (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2ce055880de585
  have hBridge2 : q11EdgeS000G035082P08AtanP3 = N3.frac (43717814742796751717192973490958318683878530978778468067259946889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36caa7383ff84466
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43717814742796751717192973490958318683878530978778468067259946889 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP3 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP3 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 3 q11EdgeS000G035082P08AtanP3 q11EdgeS000G035082P08AtanP4 q11EdgeS000G035082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e5d5e09bff2b555 : q11EdgeS000G035082P08AtanP5 = N3.frac (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP5_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP5 = N3.frac (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e5d5e09bff2b555
  have hBridge2 : q11EdgeS000G035082P08AtanP4 = N3.frac (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ac2ce055880de585
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154008465559036204119184327686528119983421207950939415188246961044914412967896996877281 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP4 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP4 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 4 q11EdgeS000G035082P08AtanP4 q11EdgeS000G035082P08AtanP5 q11EdgeS000G035082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ad6e1c84c3977a2 : q11EdgeS000G035082P08AtanP6 = N3.frac (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanP6_exact : (q11EdgeS000G035082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P08AtanP6 = N3.frac (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ad6e1c84c3977a2
  have hBridge2 : q11EdgeS000G035082P08AtanP5 = N3.frac (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e5d5e09bff2b555
  have hBridge3 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59353054523 : Int) * (59353054523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3522785081210210757529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P08AtanDown ^ 2) = (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanDown) := pow_two q11EdgeS000G035082P08AtanDown
  have hBridge10 : (q11EdgeS000G035082P08AtanDown ^ 2) = N3.frac (3522785081210210757529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542538724851449300820977202402146913489143842858243126804472413246518306743964084686941063516378386459798649 : Int) * (3522785081210210757529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P08AtanP5 * (q11EdgeS000G035082P08AtanDown ^ 2)) = N3.frac (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P08AtanP5 * (q11EdgeS000G035082P08AtanDown ^ 2)) = q11EdgeS000G035082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P08AtanDown ^ 2) 5 q11EdgeS000G035082P08AtanP5 q11EdgeS000G035082P08AtanP6 q11EdgeS000G035082P08AtanP5_exact hBridge19
def q11EdgeS000G035082P08AtanSeries : QI := ⟨((1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Rat) / (6435 * 2 ^ 520)), ((1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G035082P08AtanShifted : QI := ⟨((1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Rat) / (6435 * 2 ^ 520)), ((1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G035082P08AtanPositive : QI := ⟨((639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Rat) / (122737884521484375 * 2 ^ 520)), ((639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G035082P08AtanValue : QI := ⟨((833906661131 : Rat) / 549755813888), ((208476665283 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_19741f5ac6206670 : q11EdgeS000G035082P08AtanSeries.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c8ffaac3af2e41d : q11EdgeS000G035082P08AtanSeries.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanSeries_exact : atser q11EdgeS000G035082P08AtanRatio = q11EdgeS000G035082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P08AtanRatio q11EdgeS000G035082P08AtanDown q11EdgeS000G035082P08AtanUp q11EdgeS000G035082P08AtanH0 q11EdgeS000G035082P08AtanP6 q11EdgeS000G035082P08AtanSeries
    q11EdgeS000G035082P08AtanDown_exact q11EdgeS000G035082P08AtanUp_exact q11EdgeS000G035082P08AtanH0_exact q11EdgeS000G035082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08AtanDown = N3.frac (59353054523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P08AtanUp = N3.frac (14838263631) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G035082P08AtanH0 = N3.frac (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b303f959184cb4e
  have hBridge7 : q11EdgeS000G035082P08AtanP6 = N3.frac (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5ad6e1c84c3977a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59353054523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59353054523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (59353054523 : Int) * (1276974293039725603988372670446862923500747257242814656866183449174503155597076531026739267849010213040160184558143023099579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (75792324839256213178480989367075765872847029990375484978962122573774485135588835965433756935547404106156473022733205513661360845345817 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) = N3.frac (75792324839256213178480989367075765872847029990375484978962122573774485135588835965433756935547404106156473022733205513661360845345817) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59353054523 : Int) * (1911247325885497014499860395982515528540748046264529440702464045708527217244751711817391613772182168746985892077472559511100778321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) = N3.frac (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat)) = N3.frac (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((75792324839256213178480989367075765872847029990375484978962122573774485135588835965433756935547404106156473022733205513661360845345817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) - ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat))) = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((75792324839256213178480989367075765872847029990375484978962122573774485135588835965433756935547404106156473022733205513661360845345817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (113438366740219853556563935658638614320173181417144342374952043925385380091157214187095227871863285962328240244386022564698726719434049395883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1191154879548348510276417786870893863776540318707616193790703939847052509650268699947415924825170624251406571254663155195962122170028520435988488363899564617381 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) + ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat))) = N3.frac (1191154879548348510276417786870893863776540318707616193790703939847052509650268699947415924825170624251406571254663155195962122170028520435988488363899564617381) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14838263631 : Int) * 1099511627776 - (59353054523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P08AtanUp - q11EdgeS000G035082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1191154879548348510276417786870893863776540318707616193790703939847052509650268699947415924825170624251406571254663155195962122170028520435988488363899564617381 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) + ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P08AtanUp - q11EdgeS000G035082P08AtanDown)) = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P08AtanSeries.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19741f5ac6206670
  have hBridge52 : q11EdgeS000G035082P08AtanSeries.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8ffaac3af2e41d
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) - ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat))) = q11EdgeS000G035082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanH0) + ((q11EdgeS000G035082P08AtanDown * q11EdgeS000G035082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P08AtanUp - q11EdgeS000G035082P08AtanDown)) = q11EdgeS000G035082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bb2a00b72070bad6 : q11EdgeS000G035082P08AtanShifted.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36cdee8f11358cd : q11EdgeS000G035082P08AtanShifted.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanShifted_exact : atanS q11EdgeS000G035082P08AtanReduced = q11EdgeS000G035082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P08AtanReduced q11EdgeS000G035082P08AtanRatio q11EdgeS000G035082P08AtanIndex q11EdgeS000G035082P08AtanSeries q11EdgeS000G035082P08AtanShifted
    q11EdgeS000G035082P08AtanIndex_exact q11EdgeS000G035082P08AtanRatio_exact q11EdgeS000G035082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08AtanSeries.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19741f5ac6206670
  have hBridge5 : q11EdgeS000G035082P08AtanSeries.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c8ffaac3af2e41d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P08AtanSeries.lo) = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P08AtanSeries.hi) = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P08AtanShifted.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2a00b72070bad6
  have hBridge17 : q11EdgeS000G035082P08AtanShifted.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d36cdee8f11358cd
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P08AtanSeries.lo) = q11EdgeS000G035082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P08AtanSeries.hi) = q11EdgeS000G035082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8ed3e4c01da20494 : q11EdgeS000G035082P08AtanPositive.lo = N3.frac (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b04fa22a0a003df4 : q11EdgeS000G035082P08AtanPositive.hi = N3.frac (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P08AtanPositive_exact : atanP q11EdgeS000G035082P08AtanMagnitude = q11EdgeS000G035082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P08AtanMagnitude q11EdgeS000G035082P08AtanReduced q11EdgeS000G035082P08AtanShifted q11EdgeS000G035082P08AtanPositive
    q11EdgeS000G035082P08AtanReduced_exact q11EdgeS000G035082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08AtanMagnitude = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (57768070836275819879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54649675931275819878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P08AtanShifted.lo = N3.frac (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2a00b72070bad6
  have hBridge24 : q11EdgeS000G035082P08AtanShifted.hi = N3.frac (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d36cdee8f11358cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1191154879568436962197701196879834441950259343885108422838753029202831184685457967086721116590644794024620142089076641497728373788360728159484708479845541899941 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P08AtanShifted.hi) = N3.frac (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1191154879548348397972434714053238842778244016655388016819254336874153558447745213815889634579528579027130978110010052491004280227866181384249036124190662693211 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P08AtanShifted.lo) = N3.frac (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P08AtanPositive.lo = N3.frac (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ed3e4c01da20494
  have hBridge46 : q11EdgeS000G035082P08AtanPositive.hi = N3.frac (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04fa22a0a003df4
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P08AtanShifted.hi) = q11EdgeS000G035082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P08AtanShifted.lo) = q11EdgeS000G035082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P08AtanValue_exact : atanI q11EdgeS000G035082P08AtanArgument = q11EdgeS000G035082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P08AtanArgument q11EdgeS000G035082P08AtanMagnitude q11EdgeS000G035082P08AtanPositive q11EdgeS000G035082P08AtanValue
    q11EdgeS000G035082P08AtanMagnitude_exact q11EdgeS000G035082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08AtanArgument = N3.frac (57768070836275819879) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (57768070836275819879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57768070836275819879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P08AtanPositive.lo = N3.frac (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ed3e4c01da20494
  have hBridge10 : q11EdgeS000G035082P08AtanPositive.hi = N3.frac (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04fa22a0a003df4
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1667813322262 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269318884039329221572036742102183120520305186339067868495678189835214452782137869942486805701315912188968729792607377967330878423588216259122357142961316708587535535676850176 rfl
  have hInt13 : (639034037360171948986188199564162770489503462698307253330138400501008289222350996375084381337898955308512538910870447357065763423866586193683077917653663208559312634960031151 : Int) * 1099511627776 < ((1667813322262 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151966487196904237098660771879528890369976644986674569910821409238757966815143745270990055181027952836350386454609603171555382493867233826841024357791374491412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P08AtanPositive.lo) = N3.frac (1667813322262) 1099511627776 := root129_rdn_cert (1667813322262 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1667813322264 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 269321241540597134259782865939239208691392905205482722735714685678228761439738082884455825603358144540207179492464144208363771903350789058590853503632538723696921888300204031 rfl
  have hInt17 : (639034037360555107943396907663221814048802677182234833579969041917934349937289087351236399083375220390605030865639729491311089427322797189908585126241315810069642542952075857 : Int) * 1099511627776 ≤ (1667813322264 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151964129695636324410914648042472802198888926120259715670784913395743658157543532329021035278985720485111936754752836930522489014104661027372527997120152476303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G035082P08AtanPositive.hi) = N3.frac (1667813322264) 1099511627776 := root129_rup_cert (1667813322264 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P08AtanValue.lo = N3.frac (833906661131) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082P08AtanValue.hi = N3.frac (208476665283) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667813322262 : Int) * 549755813888 = (833906661131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P08AtanPositive.lo) = q11EdgeS000G035082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667813322264 : Int) * 137438953472 = (208476665283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P08AtanPositive.hi) = q11EdgeS000G035082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P08 : EV := ⟨⟨((-981228310363 : Rat) / 1099511627776), ((-981228308363 : Rat) / 1099511627776)⟩, ⟨((319136803557 : Rat) / 2199023255552), ((319136807021 : Rat) / 2199023255552)⟩, ⟨((833906661131 : Rat) / 549755813888), ((208476665283 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G035082P08AtU_exact : edge q11EdgeS000G035082P08U q11EdgeS000G035082Y = q11EdgeS000G035082P08 := by
  refine q11Edge082_exact q11EdgeS000G035082P08U q11EdgeS000G035082Y q11EdgeS000G035082P08LogArgument q11EdgeS000G035082P08AtanArgument q11EdgeS000G035082P08LogValue q11EdgeS000G035082P08AtanValue q11EdgeS000G035082P08
    q11EdgeS000G035082P08LogArgument_exact q11EdgeS000G035082P08AtanArgument_exact q11EdgeS000G035082P08LogValue_exact q11EdgeS000G035082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P08U = N3.frac (57768070836275819879) (50037086961665605000) := rfl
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
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (57768070836275819879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57768070836275819879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P08LogValue.lo = N3.frac (319136803557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P08LogValue.hi = N3.frac (319136807021) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319136803557 : Int) * (2199023255552 : Int) = (319136803557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) = N3.frac (319136803557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319136807021 : Int) * (2199023255552 : Int) = (319136807021 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) = N3.frac (319136807021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P08AtanValue.lo = N3.frac (833906661131) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082P08AtanValue.hi = N3.frac (208476665283) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319136803557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879886451995 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879886451995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57768070836275819879 : Int) * (-1879886451995 : Int) * (22006543573756086186296737792000 : Int) = (-21719482744600476714308600041721 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) - (1 : Rat))) = N3.frac (-21719482744600476714308600041721) (22006543573756086186296737792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (833906661131 : Int) * (85963060834984711665221632 : Int) = (8126407135363974804859375 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.lo) = N3.frac (8126407135363974804859375) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22006543573756086186296737792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21719482744600476714308600041721 : Int) * 85963060834984711665221632 + (8126407135363974804859375 : Int) * 22006543573756086186296737792000) * (22006543573756086186296737792000 : Int) = (-19639122517947299164264600041721 : Int) * 22006543573756086186296737792000 * 85963060834984711665221632 := rfl
  have hBridge57 : ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.lo)) = N3.frac (-19639122517947299164264600041721) (22006543573756086186296737792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319136807021 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879886448531 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879886448531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (57768070836275819879 : Int) * (-1879886448531 : Int) * (110032717868780430931483688960000 : Int) = (-108597413522893786194683560147749 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108597413522893786194683560147749) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (208476665283 : Int) * (21490765208746177916305408 : Int) = (2031601783843429947234375 : Int) * 10007417392333121 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.hi) = N3.frac (2031601783843429947234375) (21490765208746177916305408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108597413522893786194683560147749 : Int) * 21490765208746177916305408 + (2031601783843429947234375 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-98195612389615424864843560147749 : Int) * 110032717868780430931483688960000 * 21490765208746177916305408 := rfl
  have hBridge77 : ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.hi)) = N3.frac (-98195612389615424864843560147749) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22006543573756086186296737792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-981228310363 : Int) * 22006543573756086186296737792000 ≤ (-19639122517947299164264600041721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5889439784337665936753116053504 rfl
  have hInt80 : (-19639122517947299164264600041721 : Int) * 1099511627776 < ((-981228310363 : Int)+1) * 22006543573756086186296737792000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16117103789418420249543621738495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.lo))) = N3.frac (-981228310363) 1099511627776 := root129_rdn_cert (-981228310363 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-981228308363 : Int)-1) * 110032717868780430931483688960000 < (-98195612389615424864843560147749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109488658864713293236676409163775 rfl
  have hInt84 : (-98195612389615424864843560147749 : Int) * 1099511627776 ≤ (-981228308363 : Int) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544059004067137694807279796224 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.hi))) = N3.frac (-981228308363) 1099511627776 := root129_rup_cert (-981228308363 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P08.g.lo = N3.frac (-981228310363) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-981228310363 : Int) * 1099511627776 = (-981228310363 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.lo))) = q11EdgeS000G035082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P08.g.hi = N3.frac (-981228308363) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-981228308363 : Int) * 1099511627776 = (-981228308363 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P08AtanValue.hi))) = q11EdgeS000G035082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P08.l.lo = N3.frac (319136803557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319136803557 : Int) * 2199023255552 = (319136803557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.lo) = q11EdgeS000G035082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P08.l.hi = N3.frac (319136807021) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319136807021 : Int) * 2199023255552 = (319136807021 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P08LogValue.hi) = q11EdgeS000G035082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P08.a.lo = N3.frac (833906661131) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833906661131 : Int) * 549755813888 = (833906661131 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082P08AtanValue.lo = q11EdgeS000G035082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P08.a.hi = N3.frac (208476665283) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208476665283 : Int) * 137438953472 = (208476665283 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G035082P08AtanValue.hi = q11EdgeS000G035082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P08_exact : edge (q11EdgeS000G035082X - pinnedEdge 8) q11EdgeS000G035082Y = q11EdgeS000G035082P08 := by
  rw [q11EdgeS000G035082P08U_exact]
  exact q11EdgeS000G035082P08AtU_exact

end Li2Lean.P0.Q11Data
end
