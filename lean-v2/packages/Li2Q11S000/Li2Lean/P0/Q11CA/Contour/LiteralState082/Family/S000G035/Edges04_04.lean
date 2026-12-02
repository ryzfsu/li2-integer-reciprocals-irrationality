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
def q11EdgeS000G035082P04U : Rat := ((82786614317108622379 : Rat) / 50037086961665605000)
def q11EdgeS000G035082P04LogArgument : Rat := ((6863347896873224293506947799107219619641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082P04AtanArgument : Rat := ((82786614317108622379 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082P04U_exact : q11EdgeS000G035082X - pinnedEdge 4 = q11EdgeS000G035082P04U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 32 - (24 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (82786614317108622379 : Int) * 50037086961665605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G035082X - pinnedEdge 4) = N3.frac (82786614317108622379) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082P04U = N3.frac (82786614317108622379) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82786614317108622379 : Int) * 50037086961665605000 = (82786614317108622379 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - pinnedEdge 4) = q11EdgeS000G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082P04LogArgument_exact : q11EdgeS000G035082P04U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082P04LogArgument := by
  have hBridge1 : q11EdgeS000G035082P04U = N3.frac (82786614317108622379) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82786614317108622379 : Int) * (82786614317108622379 : Int) * (2503710071609286086054795840016025000000 : Int) = (6853623510089694334481947799107219619641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082P04U * q11EdgeS000G035082P04U) = N3.frac (6853623510089694334481947799107219619641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04U ^ 2) = (q11EdgeS000G035082P04U * q11EdgeS000G035082P04U) := pow_two q11EdgeS000G035082P04U
  have hBridge8 : (q11EdgeS000G035082P04U ^ 2) = N3.frac (6853623510089694334481947799107219619641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6853623510089694334481947799107219619641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082P04U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082P04LogArgument = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 = (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082P04U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082P04AtanArgument_exact : q11EdgeS000G035082P04U / q11EdgeS000G035082Y = q11EdgeS000G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G035082P04U = N3.frac (82786614317108622379) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82786614317108622379 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (82786614317108622379 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082P04U / q11EdgeS000G035082Y) = N3.frac (82786614317108622379) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082P04AtanArgument = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82786614317108622379 : Int) * 3118394905000000000 = (82786614317108622379 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082P04U / q11EdgeS000G035082Y) = q11EdgeS000G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082P04LogK : Int := 2
def q11EdgeS000G035082P04LogDown : Rat := ((188378711049 : Rat) / 274877906944)
def q11EdgeS000G035082P04LogUp : Rat := ((753514844197 : Rat) / 1099511627776)
def q11EdgeS000G035082P04LogY : Rat := ((-86499195895 : Rat) / 463256617993)
theorem q11EdgeS000G035082P04LogK_exact : logRed q11EdgeS000G035082P04LogArgument = q11EdgeS000G035082P04LogK := by
  have hBridge1 : q11EdgeS000G035082P04LogArgument = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (430381243222723697997341492815374525961 : Int) * 6863347896873224293506947799107219619641 + (-1179791635629656610131604419234467481404 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082P04LogArgument.num = (6863347896873224293506947799107219619641 : Int) ∧ q11EdgeS000G035082P04LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (430381243222723697997341492815374525961) (-1179791635629656610131604419234467481404) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6863347896873224293506947799107219619641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6863347896873224293506947799107219619641 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6863347896873224293506947799107219619641 = 132 := N3.log2 hInt5 hInt6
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
  have hInt21 : (6863347896873224293506947799107219619641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082P04LogArgument / pow2z (2 : Int)) = N3.frac (6863347896873224293506947799107219619641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (6863347896873224293506947799107219619641 : Int) * 3 ≤ (4 : Int) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19469317455128904496355890042934741141077 rfl
  have hBridge42 : (q11EdgeS000G035082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10014840286437144344219183360064100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10014840286437144344219183360064099999999 rfl
  have hInt45 : (2 : Int) * 10014840286437144344219183360064100000000 ≤ (6863347896873224293506947799107219619641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560363117745384192082476677193458858923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6863347896873224293506947799107219619641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G035082P04LogDown_exact : rdn (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK) = q11EdgeS000G035082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogArgument = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6863347896873224293506947799107219619641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK) = N3.frac (6863347896873224293506947799107219619641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753514844196 : Int) * 10014840286437144344219183360064100000000 ≤ (6863347896873224293506947799107219619641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556191181891219328783603472035890748416 rfl
  have hInt18 : (6863347896873224293506947799107219619641 : Int) * 1099511627776 < ((753514844196 : Int)+1) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8458649104545925015435579888028209251583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK)) = N3.frac (753514844196) 1099511627776 := root129_rdn_cert (753514844196 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P04LogDown = N3.frac (188378711049) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753514844196 : Int) * 274877906944 = (188378711049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK)) = q11EdgeS000G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P04LogUp_exact : rup (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK) = q11EdgeS000G035082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogArgument = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10014840286437144344219183360064100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6863347896873224293506947799107219619641 : Int) * 1 * (10014840286437144344219183360064100000000 : Int) = (6863347896873224293506947799107219619641 : Int) * 2503710071609286086054795840016025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK) = N3.frac (6863347896873224293506947799107219619641) (10014840286437144344219183360064100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10014840286437144344219183360064100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753514844197 : Int)-1) * 10014840286437144344219183360064100000000 < (6863347896873224293506947799107219619641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1556191181891219328783603472035890748415 rfl
  have hInt18 : (6863347896873224293506947799107219619641 : Int) * 1099511627776 ≤ (753514844197 : Int) * 10014840286437144344219183360064100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8458649104545925015435579888028209251584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK)) = N3.frac (753514844197) 1099511627776 := root129_rup_cert (753514844197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082P04LogUp = N3.frac (753514844197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753514844197 : Int) * 1099511627776 = (753514844197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082P04LogArgument / pow2z q11EdgeS000G035082P04LogK)) = q11EdgeS000G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082P04LogY_exact : logCoordinate q11EdgeS000G035082P04LogDown = q11EdgeS000G035082P04LogY := by
  have hBridge1 : q11EdgeS000G035082P04LogDown = N3.frac (188378711049) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188378711049 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86499195895 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082P04LogDown - (1 : Rat)) = N3.frac (-86499195895) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188378711049 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463256617993 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082P04LogDown + (1 : Rat)) = N3.frac (463256617993) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86499195895 : Int) * 274877906944 * (463256617993 : Int) = (-86499195895 : Int) * 274877906944 * (463256617993 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082P04LogDown - (1 : Rat)) / (q11EdgeS000G035082P04LogDown + (1 : Rat))) = N3.frac (-86499195895) (463256617993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082P04LogDown = ((q11EdgeS000G035082P04LogDown - (1 : Rat)) / (q11EdgeS000G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082P04LogDown = N3.frac (-86499195895) (463256617993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt23 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86499195895 : Int) * 463256617993 = (-86499195895 : Int) * 463256617993 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082P04LogDown = q11EdgeS000G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082P04LogH0 : Rat := ((45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476 : Rat) / 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651)
def q11EdgeS000G035082P04LogH1 : Rat := ((71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513 : Rat) / 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299)
def q11EdgeS000G035082P04LogH2 : Rat := ((1003556878371268311513326148199122914105022098995118128053290824035945376 : Rat) / 4892546845000079680696190312830603411054937075212336646108484548942016255)
def q11EdgeS000G035082P04LogH3 : Rat := ((4686713901068134945522121970326646288414862040399 : Rat) / 31916830978961095195511425111719035251164241735893)
def q11EdgeS000G035082P04LogH4 : Rat := ((2428012633271769908487764 : Rat) / 21246062717316920803456851)
def q11EdgeS000G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P04LogP1 : Rat := ((7482110890481584851025 : Rat) / 214606694114312331348049)
def q11EdgeS000G035082P04LogP2 : Rat := ((55981983377463134616858284293236771443550625 : Rat) / 46056033158674019041142027578238146105576106401)
def q11EdgeS000G035082P04LogP3 : Rat := ((418863407499275975215250956524032018261126679569500551937670640625 : Rat) / 9883933020202181173123616793597178608191792071136033628501988987761649)
def q11EdgeS000G035082P04LogP4 : Rat := ((3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625 : Rat) / 2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801)
def q11EdgeS000G035082P04LogP5 : Rat := ((23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625 : Rat) / 455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249)
def q11EdgeS000G035082P04LogP6 : Rat := ((175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625 : Rat) / 97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201)
theorem q11EdgeS000G035082P04LogH6_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 6 0 = q11EdgeS000G035082P04LogH6 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082P04LogH5_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 5 1 = q11EdgeS000G035082P04LogH5 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214606694114312331348049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH6)) = q11EdgeS000G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 5 0 q11EdgeS000G035082P04LogH6 q11EdgeS000G035082P04LogH5 q11EdgeS000G035082P04LogH6_exact hBridge32
theorem q11EdgeS000G035082P04LogH4_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 4 2 = q11EdgeS000G035082P04LogH4 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH4 = N3.frac (2428012633271769908487764) (21246062717316920803456851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2360673635257435644828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (1 : Int) * (2360673635257435644828539 : Int) = (7482110890481584851025 : Int) * 214606694114312331348049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH5) = N3.frac (7482110890481584851025) (2360673635257435644828539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2360673635257435644828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21246062717316920803456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2360673635257435644828539 + (7482110890481584851025 : Int) * 9) * (21246062717316920803456851 : Int) = (2428012633271769908487764 : Int) * 9 * 2360673635257435644828539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH5)) = N3.frac (2428012633271769908487764) (21246062717316920803456851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21246062717316920803456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21246062717316920803456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2428012633271769908487764 : Int) * 21246062717316920803456851 = (2428012633271769908487764 : Int) * 21246062717316920803456851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH5)) = q11EdgeS000G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 4 1 q11EdgeS000G035082P04LogH5 q11EdgeS000G035082P04LogH4 q11EdgeS000G035082P04LogH5_exact hBridge32
theorem q11EdgeS000G035082P04LogH3_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 3 3 = q11EdgeS000G035082P04LogH3 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH3 = N3.frac (4686713901068134945522121970326646288414862040399) (31916830978961095195511425111719035251164241735893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH4 = N3.frac (2428012633271769908487764) (21246062717316920803456851) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21246062717316920803456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4559547282708727885073060730245576464452034533699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (2428012633271769908487764 : Int) * (4559547282708727885073060730245576464452034533699 : Int) = (18166659765629580064151605725867117708975358100 : Int) * 214606694114312331348049 * 21246062717316920803456851 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH4) = N3.frac (18166659765629580064151605725867117708975358100) (4559547282708727885073060730245576464452034533699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4559547282708727885073060730245576464452034533699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31916830978961095195511425111719035251164241735893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4559547282708727885073060730245576464452034533699 + (18166659765629580064151605725867117708975358100 : Int) * 7) * (31916830978961095195511425111719035251164241735893 : Int) = (4686713901068134945522121970326646288414862040399 : Int) * 7 * 4559547282708727885073060730245576464452034533699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH4)) = N3.frac (4686713901068134945522121970326646288414862040399) (31916830978961095195511425111719035251164241735893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31916830978961095195511425111719035251164241735893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31916830978961095195511425111719035251164241735893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4686713901068134945522121970326646288414862040399 : Int) * 31916830978961095195511425111719035251164241735893 = (4686713901068134945522121970326646288414862040399 : Int) * 31916830978961095195511425111719035251164241735893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH4)) = q11EdgeS000G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 3 2 q11EdgeS000G035082P04LogH4 q11EdgeS000G035082P04LogH3 q11EdgeS000G035082P04LogH4_exact hBridge32
theorem q11EdgeS000G035082P04LogH2_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 2 4 = q11EdgeS000G035082P04LogH2 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH2 = N3.frac (1003556878371268311513326148199122914105022098995118128053290824035945376) (4892546845000079680696190312830603411054937075212336646108484548942016255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH3 = N3.frac (4686713901068134945522121970326646288414862040399) (31916830978961095195511425111719035251164241735893) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31916830978961095195511425111719035251164241735893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (978509369000015936139238062566120682210987415042467329221696909788403251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (4686713901068134945522121970326646288414862040399 : Int) * (978509369000015936139238062566120682210987415042467329221696909788403251 : Int) = (5009501874250475074817617126600446378806936790530159766318782849508425 : Int) * 214606694114312331348049 * 31916830978961095195511425111719035251164241735893 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH3) = N3.frac (5009501874250475074817617126600446378806936790530159766318782849508425) (978509369000015936139238062566120682210987415042467329221696909788403251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (978509369000015936139238062566120682210987415042467329221696909788403251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4892546845000079680696190312830603411054937075212336646108484548942016255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 978509369000015936139238062566120682210987415042467329221696909788403251 + (5009501874250475074817617126600446378806936790530159766318782849508425 : Int) * 5) * (4892546845000079680696190312830603411054937075212336646108484548942016255 : Int) = (1003556878371268311513326148199122914105022098995118128053290824035945376 : Int) * 5 * 978509369000015936139238062566120682210987415042467329221696909788403251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH3)) = N3.frac (1003556878371268311513326148199122914105022098995118128053290824035945376) (4892546845000079680696190312830603411054937075212336646108484548942016255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4892546845000079680696190312830603411054937075212336646108484548942016255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4892546845000079680696190312830603411054937075212336646108484548942016255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1003556878371268311513326148199122914105022098995118128053290824035945376 : Int) * 4892546845000079680696190312830603411054937075212336646108484548942016255 = (1003556878371268311513326148199122914105022098995118128053290824035945376 : Int) * 4892546845000079680696190312830603411054937075212336646108484548942016255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH3)) = q11EdgeS000G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 2 3 q11EdgeS000G035082P04LogH3 q11EdgeS000G035082P04LogH2 q11EdgeS000G035082P04LogH3_exact hBridge32
theorem q11EdgeS000G035082P04LogH1_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 1 5 = q11EdgeS000G035082P04LogH1 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH1 = N3.frac (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513) (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH2 = N3.frac (1003556878371268311513326148199122914105022098995118128053290824035945376) (4892546845000079680696190312830603411054937075212336646108484548942016255) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4892546845000079680696190312830603411054937075212336646108484548942016255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (1003556878371268311513326148199122914105022098995118128053290824035945376 : Int) * (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) = (1501744769775873977290262249600571981891286426241392468298567708151448316793818976629199522080 : Int) * 214606694114312331348049 * 4892546845000079680696190312830603411054937075212336646108484548942016255 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH2) = N3.frac (1501744769775873977290262249600571981891286426241392468298567708151448316793818976629199522080) (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 + (1501744769775873977290262249600571981891286426241392468298567708151448316793818976629199522080 : Int) * 3) * (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) = (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513 : Int) * 3 * 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH2)) = N3.frac (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513) (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513 : Int) * 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 = (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513 : Int) * 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH2)) = q11EdgeS000G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 1 4 q11EdgeS000G035082P04LogH2 q11EdgeS000G035082P04LogH1 q11EdgeS000G035082P04LogH2_exact hBridge32
theorem q11EdgeS000G035082P04LogH0_exact : hsum (q11EdgeS000G035082P04LogY ^ 2) 0 6 = q11EdgeS000G035082P04LogH0 := by
  have hBridge1 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt2 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge6 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge8 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082P04LogH0 = N3.frac (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476) (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082P04LogH1 = N3.frac (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513) (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299) := rfl
  have hInt19 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7482110890481584851025 : Int) * (71499965050100938383442653034464007337727081381839301026731511072317369062678377024873214224513 : Int) * (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) = (534970667170412926694920837032257629002880816619439885791477151025789988902450075486899587105543971838395004008175825 : Int) * 214606694114312331348049 * 209994660840975193218457172354590306067507384866793725675298830092497762237653674144732044107299 := rfl
  have hBridge23 : ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH1) = N3.frac (534970667170412926694920837032257629002880816619439885791477151025789988902450075486899587105543971838395004008175825) (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 + (534970667170412926694920837032257629002880816619439885791477151025789988902450075486899587105543971838395004008175825 : Int) * 1) * (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) = (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476 : Int) * 1 * 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH1)) = N3.frac (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476) (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476 : Int) * 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 = (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476 : Int) * 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082P04LogY ^ 2) * q11EdgeS000G035082P04LogH1)) = q11EdgeS000G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 0 5 q11EdgeS000G035082P04LogH1 q11EdgeS000G035082P04LogH0 q11EdgeS000G035082P04LogH1_exact hBridge32
theorem q11EdgeS000G035082P04LogP0_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P04LogP0 := by
  have hBridge1 : q11EdgeS000G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082P04LogP1_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P04LogP1 := by
  have hBridge1 : q11EdgeS000G035082P04LogP1 = N3.frac (7482110890481584851025) (214606694114312331348049) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7482110890481584851025 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 1 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP0 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7482110890481584851025 : Int) * 214606694114312331348049 = (7482110890481584851025 : Int) * 214606694114312331348049 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP0 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 0 q11EdgeS000G035082P04LogP0 q11EdgeS000G035082P04LogP1 q11EdgeS000G035082P04LogP0_exact hBridge19
theorem q11EdgeS000G035082P04LogP2_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P04LogP2 := by
  have hBridge1 : q11EdgeS000G035082P04LogP2 = N3.frac (55981983377463134616858284293236771443550625) (46056033158674019041142027578238146105576106401) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP1 = N3.frac (7482110890481584851025) (214606694114312331348049) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46056033158674019041142027578238146105576106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7482110890481584851025 : Int) * (7482110890481584851025 : Int) * (46056033158674019041142027578238146105576106401 : Int) = (55981983377463134616858284293236771443550625 : Int) * 214606694114312331348049 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP1 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (55981983377463134616858284293236771443550625) (46056033158674019041142027578238146105576106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46056033158674019041142027578238146105576106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46056033158674019041142027578238146105576106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55981983377463134616858284293236771443550625 : Int) * 46056033158674019041142027578238146105576106401 = (55981983377463134616858284293236771443550625 : Int) * 46056033158674019041142027578238146105576106401 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP1 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 1 q11EdgeS000G035082P04LogP1 q11EdgeS000G035082P04LogP2 q11EdgeS000G035082P04LogP1_exact hBridge19
theorem q11EdgeS000G035082P04LogP3_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P04LogP3 := by
  have hBridge1 : q11EdgeS000G035082P04LogP3 = N3.frac (418863407499275975215250956524032018261126679569500551937670640625) (9883933020202181173123616793597178608191792071136033628501988987761649) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP2 = N3.frac (55981983377463134616858284293236771443550625) (46056033158674019041142027578238146105576106401) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (46056033158674019041142027578238146105576106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9883933020202181173123616793597178608191792071136033628501988987761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55981983377463134616858284293236771443550625 : Int) * (7482110890481584851025 : Int) * (9883933020202181173123616793597178608191792071136033628501988987761649 : Int) = (418863407499275975215250956524032018261126679569500551937670640625 : Int) * 46056033158674019041142027578238146105576106401 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP2 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (418863407499275975215250956524032018261126679569500551937670640625) (9883933020202181173123616793597178608191792071136033628501988987761649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9883933020202181173123616793597178608191792071136033628501988987761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9883933020202181173123616793597178608191792071136033628501988987761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418863407499275975215250956524032018261126679569500551937670640625 : Int) * 9883933020202181173123616793597178608191792071136033628501988987761649 = (418863407499275975215250956524032018261126679569500551937670640625 : Int) * 9883933020202181173123616793597178608191792071136033628501988987761649 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP2 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 2 q11EdgeS000G035082P04LogP2 q11EdgeS000G035082P04LogP3 q11EdgeS000G035082P04LogP2_exact hBridge19
theorem q11EdgeS000G035082P04LogP4_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P04LogP4 := by
  have hBridge1 : q11EdgeS000G035082P04LogP4 = N3.frac (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625) (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP3 = N3.frac (418863407499275975215250956524032018261126679569500551937670640625) (9883933020202181173123616793597178608191792071136033628501988987761649) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (9883933020202181173123616793597178608191792071136033628501988987761649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418863407499275975215250956524032018261126679569500551937670640625 : Int) * (7482110890481584851025 : Int) * (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 : Int) = (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625 : Int) * 9883933020202181173123616793597178608191792071136033628501988987761649 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP3 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625) (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625 : Int) * 2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 = (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625 : Int) * 2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP3 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 3 q11EdgeS000G035082P04LogP3 q11EdgeS000G035082P04LogP4 q11EdgeS000G035082P04LogP3_exact hBridge19
theorem q11EdgeS000G035082P04LogP5_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P04LogP5 := by
  have hBridge1 : q11EdgeS000G035082P04LogP5 = N3.frac (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625) (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP4 = N3.frac (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625) (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3133982462874558712973761964210774734745869504223115363042986935892147296800906937890625 : Int) * (7482110890481584851025 : Int) * (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 : Int) = (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625 : Int) * 2121158190312880739580375478329195010782902877442360865407058889823209719572259334795273172801 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP4 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625) (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625 : Int) * 455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 = (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625 : Int) * 455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP4 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 4 q11EdgeS000G035082P04LogP4 q11EdgeS000G035082P04LogP5 q11EdgeS000G035082P04LogP4_exact hBridge19
theorem q11EdgeS000G035082P04LogP6_exact : (q11EdgeS000G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P04LogP6 := by
  have hBridge1 : q11EdgeS000G035082P04LogP6 = N3.frac (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625) (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201) := rfl
  have hBridge2 : q11EdgeS000G035082P04LogP5 = N3.frac (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625) (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249) := rfl
  have hBridge3 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hInt4 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge8 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge10 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge9.trans hBridge8
  have hInt11 : (455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23448804316052034927783775627739312788447188932399095903975615711638812809070768943265220168175195568369140625 : Int) * (7482110890481584851025 : Int) * (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 : Int) = (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625 : Int) * 455214746916544699030293332329541696258673510144153998055010024867063704780094390441292349626075703274808141651215249 * 214606694114312331348049 := rfl
  have hBridge15 : (q11EdgeS000G035082P04LogP5 * (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625) (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625 : Int) * 97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 = (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625 : Int) * 97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 := rfl
  have hBridge19 : (q11EdgeS000G035082P04LogP5 * (q11EdgeS000G035082P04LogY ^ 2)) = q11EdgeS000G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04LogY ^ 2) 5 q11EdgeS000G035082P04LogP5 q11EdgeS000G035082P04LogP6 q11EdgeS000G035082P04LogP5_exact hBridge19
def q11EdgeS000G035082P04LogPositive : QI := ⟨((1108771377403 : Rat) / 1099511627776), ((1108771378933 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P04LogPositive_exact : logPos q11EdgeS000G035082P04LogArgument q11EdgeS000G035082P04LogK = q11EdgeS000G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082P04LogArgument q11EdgeS000G035082P04LogK q11EdgeS000G035082P04LogDown q11EdgeS000G035082P04LogUp q11EdgeS000G035082P04LogY q11EdgeS000G035082P04LogH0 q11EdgeS000G035082P04LogP6 q11EdgeS000G035082P04LogPositive
    q11EdgeS000G035082P04LogDown_exact q11EdgeS000G035082P04LogUp_exact q11EdgeS000G035082P04LogY_exact q11EdgeS000G035082P04LogH0_exact q11EdgeS000G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04LogDown = N3.frac (188378711049) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G035082P04LogUp = N3.frac (753514844197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082P04LogY = N3.frac (-86499195895) (463256617993) := rfl
  have hBridge7 : q11EdgeS000G035082P04LogH0 = N3.frac (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476) (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651) := rfl
  have hBridge8 : q11EdgeS000G035082P04LogP6 = N3.frac (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625) (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188378711049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188378711048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463256617993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463256617992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86499195895 : Int) * 1 < (0 : Int) * 463256617993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86499195894 rfl
  have hBridge16 : q11EdgeS000G035082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082P04LogY) = N3.frac (86499195895) (463256617993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86499195895) (463256617993))
  have hInt18 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86499195895 : Int) * (45601230611908338130693960737656885558611558320890685693237469612865096762131794729174842200087038596044401027478485476 : Int) * (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) = (-3944469779752530059750795022140021647229937687409940692660221760797327817035768330086823147171041537569670416593800793086436321020 : Int) * 463256617993 * 45066259944737925203999039900624627929608677504271245807445992461839306773229344653687942612981494624206006023470309651 := rfl
  have hBridge22 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0) = N3.frac (-3944469779752530059750795022140021647229937687409940692660221760797327817035768330086823147171041537569670416593800793086436321020) (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3944469779752530059750795022140021647229937687409940692660221760797327817035768330086823147171041537569670416593800793086436321020 : Int) * (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) = (-7888939559505060119501590044280043294459875374819881385320443521594655634071536660173646294342083075139340833187601586172872642040 : Int) * 1 * 20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) = N3.frac (-7888939559505060119501590044280043294459875374819881385320443521594655634071536660173646294342083075139340833187601586172872642040) (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45256526650683660629568180281883296010511967064293004927896527471779837473752811549364130872836102391653878040129465967052443498303719449041916915823593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86499195895 : Int) * (175446554141904521273091647446469744514653841307750966112379796007268645663142118116342704008775839921728963614147199040097900390625 : Int) * (45256526650683660629568180281883296010511967064293004927896527471779837473752811549364130872836102391653878040129465967052443498303719449041916915823593 : Int) = (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 463256617993 * 97692131947843010746158582362888998354368226322399958703133577646378648210218255504416039797119562510456601782864680369299108989499235199201 := rfl
  have hBridge32 : ((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) = N3.frac (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375) (45256526650683660629568180281883296010511967064293004927896527471779837473752811549364130872836102391653878040129465967052443498303719449041916915823593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463256617993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86499195895 : Int) * (-86499195895 : Int) * (214606694114312331348049 : Int) = (7482110890481584851025 : Int) * 463256617993 * 463256617993 := rfl
  have hBridge37 : (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) = N3.frac (7482110890481584851025) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082P04LogY ^ 2) = (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogY) := pow_two q11EdgeS000G035082P04LogY
  have hBridge39 : (q11EdgeS000G035082P04LogY ^ 2) = N3.frac (7482110890481584851025) (214606694114312331348049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214606694114312331348049 - (7482110890481584851025 : Int) * 1) * (214606694114312331348049 : Int) = (207124583223830746497024 : Int) * 1 * 214606694114312331348049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2)) = N3.frac (207124583223830746497024) (214606694114312331348049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45256526650683660629568180281883296010511967064293004927896527471779837473752811549364130872836102391653878040129465967052443498303719449041916915823593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214606694114312331348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43678689797476816617472308437804684133379068858966462648867459651493784995230719680262959869165218080460863275716477567364386283481958009638716249735168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207124583223830746497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 214606694114312331348049 * (43678689797476816617472308437804684133379068858966462648867459651493784995230719680262959869165218080460863275716477567364386283481958009638716249735168 : Int) = (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 45256526650683660629568180281883296010511967064293004927896527471779837473752811549364130872836102391653878040129465967052443498303719449041916915823593 * (207124583223830746497024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))) = N3.frac (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375) (43678689797476816617472308437804684133379068858966462648867459651493784995230719680262959869165218080460863275716477567364386283481958009638716249735168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43678689797476816617472308437804684133379068858966462648867459651493784995230719680262959869165218080460863275716477567364386283481958009638716249735168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * (21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 : Int) = (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 1 * 43678689797476816617472308437804684133379068858966462648867459651493784995230719680262959869165218080460863275716477567364386283481958009638716249735168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2)))) = N3.frac (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375) (21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G035082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G035082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753514844197 : Int) * 274877906944 - (188378711049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753514844196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188378711049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (753514844196 : Int) = (1 : Int) * 1099511627776 * (188378711049 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) / q11EdgeS000G035082P04LogDown) = N3.frac (1) (753514844196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7888939559505060119501590044280043294459875374819881385320443521594655634071536660173646294342083075139340833187601586172872642040 : Int) * 21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 - (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443) * (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) = (-272332220224220282294772702645713948960342162733305669581073320419066401693033795023892648818116011995044412603973363042411872042243668199738342563532535 : Int) * 20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 * 21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) = N3.frac (-272332220224220282294772702645713948960342162733305669581073320419066401693033795023892648818116011995044412603973363042411872042243668199738342563532535) (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-272332220224220282294772702645713948960342162733305669581073320419066401693033795023892648818116011995044412603973363042411872042243668199738342563532535 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) * (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Int) = (346549931686880755714395070464654137181015043796176771753544870253107441196384970318848497596830672203459670604265770991916730267136678104693942353734989738753570638749 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogK : Rat) * L2.lo)) = N3.frac (346549931686880755714395070464654137181015043796176771753544870253107441196384970318848497596830672203459670604265770991916730267136678104693942353734989738753570638749) (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7888939559505060119501590044280043294459875374819881385320443521594655634071536660173646294342083075139340833187601586172872642040 : Int) * 21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 + (15175985855823322813987349204760462956963644317393393799630246559472869425107472256170755955009103176532795090755445763134984245866868896484375 : Int) * 20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443) * (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) = (-272332219222605215810433396922548901446151607573705144633109329643470128767824412966799479910846118964443602952808887052552451675334707972524995395563785 : Int) * 20877243167592694306728389823182427942874485608574117144874210964873049367997843995211252109692074497903984823351042230170728150443 * 21839344898738408308736154218902342066689534429483231324433729825746892497615359840131479934582609040230431637858238783682193141740979004819358124867584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) = N3.frac (-272332219222605215810433396922548901446151607573705144633109329643470128767824412966799479910846118964443602952808887052552451675334707972524995395563785) (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753514844196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-272332219222605215810433396922548901446151607573705144633109329643470128767824412966799479910846118964443602952808887052552451675334707972524995395563785 : Int) * 753514844196 + (1 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) * (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) = (-272332219221648766992988596185525713957668324900035571599278412413290847379793113213974475015294734341271992663754025875332472331269660698896630031167753 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 * 753514844196 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) / q11EdgeS000G035082P04LogDown)) = N3.frac (-272332219221648766992988596185525713957668324900035571599278412413290847379793113213974475015294734341271992663754025875332472331269660698896630031167753) (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-272332219221648766992988596185525713957668324900035571599278412413290847379793113213974475015294734341271992663754025875332472331269660698896630031167753 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272) * (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Int) = (346549932164944107966985966700837766193623774117926293275206827649672615099208088518396011896063103330636478778352241292464620071534571657743381440515388400518706230371 : Int) * 720698381658367474188293089223777288200754636172946633706313084249647452421306874724338837841226098327604244049321879861512373677452307159038818120630272 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) / q11EdgeS000G035082P04LogDown)) + ((q11EdgeS000G035082P04LogK : Rat) * L2.hi)) = N3.frac (346549932164944107966985966700837766193623774117926293275206827649672615099208088518396011896063103330636478778352241292464620071534571657743381440515388400518706230371) (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108771377403 : Int) * 343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 ≤ (346549931686880755714395070464654137181015043796176771753544870253107441196384970318848497596830672203459670604265770991916730267136678104693942353734989738753570638749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103042751353488550294527903471998031181386268900557273537653257348212394139329134434805649184266892732473231122783283771811842120476427171863042775595442343113050292224 rfl
  have hInt115 : (346549931686880755714395070464654137181015043796176771753544870253107441196384970318848497596830672203459670604265770991916730267136678104693942353734989738753570638749 : Int) * 1099511627776 < ((1108771377403 : Int)+1) * 343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240613016878078581791412023259005390697788266933252881237161865375198904813396693127688074609347541665989180781228385321087658572583640557628581160404557656886949707775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogK : Rat) * L2.lo))) = N3.frac (1108771377403) 1099511627776 := root129_rdn_cert (1108771377403 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108771378933 : Int)-1) * 343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 < (346549932164944107966985966700837766193623774117926293275206827649672615099208088518396011896063103330636478778352241292464620071534571657743381440515388400518706230371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289587740584836224937353617464090682178945603436513844757068122417897828810076625185588264759779524329362771822631504203877466530597847688845100279191730092771058384895 rfl
  have hInt119 : (346549932164944107966985966700837766193623774117926293275206827649672615099208088518396011896063103330636478778352241292464620071534571657743381440515388400518706230371 : Int) * 1099511627776 ≤ (1108771378933 : Int) * 343655768231567132085939926731003421879174535833810154774815122723411298952725827562493723793614434398462411904011669092899500693060067729491623936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54068027646730907148586309266912739700228932397296310017747000305513470142649202376905459033834910069099640081380164889022034162462220040646523656808269907228941615104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) / q11EdgeS000G035082P04LogDown)) + ((q11EdgeS000G035082P04LogK : Rat) * L2.hi))) = N3.frac (1108771378933) 1099511627776 := root129_rup_cert (1108771378933 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082P04LogPositive.lo = N3.frac (1108771377403) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082P04LogPositive.hi = N3.frac (1108771378933) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108771377403 : Int) * 1099511627776 = (1108771377403 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogK : Rat) * L2.lo))) = q11EdgeS000G035082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108771378933 : Int) * 1099511627776 = (1108771378933 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082P04LogY * q11EdgeS000G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082P04LogY) * q11EdgeS000G035082P04LogP6) / ((1 : Rat) - (q11EdgeS000G035082P04LogY ^ 2))))) + ((q11EdgeS000G035082P04LogUp - q11EdgeS000G035082P04LogDown) / q11EdgeS000G035082P04LogDown)) + ((q11EdgeS000G035082P04LogK : Rat) * L2.hi))) = q11EdgeS000G035082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082P04LogValue : QI := ⟨((1108771377403 : Rat) / 1099511627776), ((1108771378933 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082P04LogValue_exact : logI q11EdgeS000G035082P04LogArgument = q11EdgeS000G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082P04LogArgument q11EdgeS000G035082P04LogK q11EdgeS000G035082P04LogPositive q11EdgeS000G035082P04LogValue q11EdgeS000G035082P04LogK_exact q11EdgeS000G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04LogArgument = N3.frac (6863347896873224293506947799107219619641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (6863347896873224293506947799107219619641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6863347896873224293506947799107219619640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P04LogPositive.lo = N3.frac (1108771377403) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082P04LogPositive.hi = N3.frac (1108771378933) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082P04LogValue.lo = N3.frac (1108771377403) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082P04LogValue.hi = N3.frac (1108771378933) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108771377403 : Int) * 1099511627776 = (1108771377403 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082P04LogPositive.lo = q11EdgeS000G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108771378933 : Int) * 1099511627776 = (1108771378933 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082P04LogPositive.hi = q11EdgeS000G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082P04AtanMagnitude : Rat := ((82786614317108622379 : Rat) / 3118394905000000000)
def q11EdgeS000G035082P04AtanReduced : Rat := ((3118394905000000000 : Rat) / 82786614317108622379)
def q11EdgeS000G035082P04AtanRatio : Rat := ((3118394905000000000 : Rat) / 82786614317108622379)
def q11EdgeS000G035082P04AtanDown : Rat := ((41416254141 : Rat) / 1099511627776)
def q11EdgeS000G035082P04AtanUp : Rat := ((20708127071 : Rat) / 549755813888)
def q11EdgeS000G035082P04AtanIndex : Nat := 0
theorem q11EdgeS000G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082P04AtanArgument = q11EdgeS000G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082P04AtanArgument = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (82786614317108622379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82786614317108622379 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082P04AtanMagnitude = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82786614317108622379 : Int) * 3118394905000000000 = (82786614317108622379 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082P04AtanArgument = q11EdgeS000G035082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082P04AtanMagnitude = q11EdgeS000G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G035082P04AtanMagnitude = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (82786614317108622379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79668219412108622378 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (82786614317108622379 : Int) = (3118394905000000000 : Int) * 1 * (82786614317108622379 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082P04AtanMagnitude) = N3.frac (3118394905000000000) (82786614317108622379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082P04AtanReduced = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hInt14 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 82786614317108622379 = (3118394905000000000 : Int) * 82786614317108622379 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082P04AtanMagnitude) = q11EdgeS000G035082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082P04AtanIndex_exact : atIdx q11EdgeS000G035082P04AtanReduced = q11EdgeS000G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G035082P04AtanReduced = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (82786614317108622379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82786614317108622378 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 82786614317108622379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57839455077108622378 rfl
  have hBridge13 : q11EdgeS000G035082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082P04AtanIndex]
theorem q11EdgeS000G035082P04AtanRatio_exact : (q11EdgeS000G035082P04AtanReduced - (q11EdgeS000G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082P04AtanReduced * ((q11EdgeS000G035082P04AtanIndex : Rat) / 4)) = q11EdgeS000G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G035082P04AtanReduced = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 82786614317108622379) * (82786614317108622379 : Int) = (3118394905000000000 : Int) * 82786614317108622379 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082P04AtanReduced - ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (82786614317108622379) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82786614317108622379 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082P04AtanReduced * ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082P04AtanReduced * ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (82786614317108622379 : Int) = (3118394905000000000 : Int) * 82786614317108622379 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P04AtanReduced - ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P04AtanReduced * ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (82786614317108622379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082P04AtanRatio = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hInt35 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82786614317108622379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 82786614317108622379 = (3118394905000000000 : Int) * 82786614317108622379 := rfl
  have hBridge38 : ((q11EdgeS000G035082P04AtanReduced - ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082P04AtanReduced * ((q11EdgeS000G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082P04AtanDown_exact : rdn q11EdgeS000G035082P04AtanRatio = q11EdgeS000G035082P04AtanDown := by
  have hBridge1 : q11EdgeS000G035082P04AtanRatio = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hInt2 : 0 < (82786614317108622379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41416254141 : Int) * 82786614317108622379 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14615012528935978561 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((41416254141 : Int)+1) * 82786614317108622379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68171601788172643817 rfl
  have hBridge5 : (rdn q11EdgeS000G035082P04AtanRatio) = N3.frac (41416254141) 1099511627776 := root129_rdn_cert (41416254141 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41416254141 : Int) * 1099511627776 = (41416254141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082P04AtanRatio) = q11EdgeS000G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082P04AtanUp_exact : rup q11EdgeS000G035082P04AtanRatio = q11EdgeS000G035082P04AtanUp := by
  have hBridge1 : q11EdgeS000G035082P04AtanRatio = N3.frac (3118394905000000000) (82786614317108622379) := rfl
  have hInt2 : 0 < (82786614317108622379 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41416254142 : Int)-1) * 82786614317108622379 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14615012528935978560 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (41416254142 : Int) * 82786614317108622379 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68171601788172643818 rfl
  have hBridge5 : (rup q11EdgeS000G035082P04AtanRatio) = N3.frac (41416254142) 1099511627776 := root129_rup_cert (41416254142 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082P04AtanUp = N3.frac (20708127071) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41416254142 : Int) * 549755813888 = (20708127071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082P04AtanRatio) = q11EdgeS000G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082P04AtanH0 : Rat := ((993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G035082P04AtanH1 : Rat := ((821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G035082P04AtanH2 : Rat := ((135909495223898188436877075483441999462851645870133526129167986358549592277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G035082P04AtanH3 : Rat := ((16058797140588951653260603400694871415672797725495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G035082P04AtanH4 : Rat := ((13282746260797273824937007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082P04AtanP1 : Rat := ((1715306107071899647881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082P04AtanP2 : Rat := ((2942275040958155259208027377899411787790161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082P04AtanP3 : Rat := ((5046902346440747386987643560726443322703826626792360271016298841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082P04AtanP4 : Rat := ((8656982416645314208143079744008176001137413880674054181136075202491287603679768405921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082P04AtanP5 : Rat := ((14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082P04AtanP6 : Rat := ((25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082P04AtanH6_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 6 0 = q11EdgeS000G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082P04AtanH5_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 5 1 = q11EdgeS000G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1715306107071899647881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH6)) = q11EdgeS000G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 5 0 q11EdgeS000G035082P04AtanH6 q11EdgeS000G035082P04AtanH5 q11EdgeS000G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3ff87c15edfb882 : q11EdgeS000G035082P04AtanH4 = N3.frac (13282746260797273824937007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanH4_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 4 2 = q11EdgeS000G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH4 = N3.frac (13282746260797273824937007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3ff87c15edfb882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1715306107071899647881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1715306107071899647881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH5) = N3.frac (-1715306107071899647881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1715306107071899647881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282746260797273824937007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH5)) = N3.frac (13282746260797273824937007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282746260797273824937007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282746260797273824937007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH5)) = q11EdgeS000G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 4 1 q11EdgeS000G035082P04AtanH5 q11EdgeS000G035082P04AtanH4 q11EdgeS000G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97711905e7206b66 : q11EdgeS000G035082P04AtanH3 = N3.frac (16058797140588951653260603400694871415672797725495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanH3_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 3 3 = q11EdgeS000G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH3 = N3.frac (16058797140588951653260603400694871415672797725495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97711905e7206b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH4 = N3.frac (13282746260797273824937007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3ff87c15edfb882
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1715306107071899647881 : Int) * (13282746260797273824937007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2531552864425778139989965597748828648922892463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH4) = N3.frac (-2531552864425778139989965597748828648922892463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2531552864425778139989965597748828648922892463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16058797140588951653260603400694871415672797725495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH4)) = N3.frac (16058797140588951653260603400694871415672797725495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16058797140588951653260603400694871415672797725495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16058797140588951653260603400694871415672797725495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH4)) = q11EdgeS000G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 3 2 q11EdgeS000G035082P04AtanH4 q11EdgeS000G035082P04AtanH3 q11EdgeS000G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2f29914fc12bff3 : q11EdgeS000G035082P04AtanH2 = N3.frac (135909495223898188436877075483441999462851645870133526129167986358549592277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanH2_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 2 4 = q11EdgeS000G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH2 = N3.frac (135909495223898188436877075483441999462851645870133526129167986358549592277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2f29914fc12bff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH3 = N3.frac (16058797140588951653260603400694871415672797725495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97711905e7206b66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1715306107071899647881 : Int) * (16058797140588951653260603400694871415672797725495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27545752807480988207366414752545251172922837857826729239138228196426095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH3) = N3.frac (-27545752807480988207366414752545251172922837857826729239138228196426095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27545752807480988207366414752545251172922837857826729239138228196426095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135909495223898188436877075483441999462851645870133526129167986358549592277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH3)) = N3.frac (135909495223898188436877075483441999462851645870133526129167986358549592277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135909495223898188436877075483441999462851645870133526129167986358549592277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135909495223898188436877075483441999462851645870133526129167986358549592277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH3)) = q11EdgeS000G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 2 3 q11EdgeS000G035082P04AtanH3 q11EdgeS000G035082P04AtanH2 q11EdgeS000G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_491d583f4ddaa82f : q11EdgeS000G035082P04AtanH1 = N3.frac (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanH1_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 1 5 = q11EdgeS000G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH1 = N3.frac (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_491d583f4ddaa82f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH2 = N3.frac (135909495223898188436877075483441999462851645870133526129167986358549592277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2f29914fc12bff3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1715306107071899647881 : Int) * (135909495223898188436877075483441999462851645870133526129167986358549592277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-233126387166611739822294762589853286581460685403306990753009826212852898437775662737592417015037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH2) = N3.frac (-233126387166611739822294762589853286581460685403306990753009826212852898437775662737592417015037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-233126387166611739822294762589853286581460685403306990753009826212852898437775662737592417015037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH2)) = N3.frac (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH2)) = q11EdgeS000G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 1 4 q11EdgeS000G035082P04AtanH2 q11EdgeS000G035082P04AtanH1 q11EdgeS000G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bbe72b23767241bf : q11EdgeS000G035082P04AtanH0 = N3.frac (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanH0_exact : hsum (-q11EdgeS000G035082P04AtanDown ^ 2) 0 6 = q11EdgeS000G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge8 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (-1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082P04AtanH0 = N3.frac (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbe72b23767241bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082P04AtanH1 = N3.frac (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_491d583f4ddaa82f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1715306107071899647881 : Int) * (821655629668050546502616472587508004262296859051101395457351989532916035730233284770627626219536649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-469796973159871411884399899372466104015577315547666880011428134604340764868796939509956616452759554305523670422024896923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH1) = N3.frac (-469796973159871411884399899372466104015577315547666880011428134604340764868796939509956616452759554305523670422024896923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-469796973159871411884399899372466104015577315547666880011428134604340764868796939509956616452759554305523670422024896923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH1)) = N3.frac (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082P04AtanDown ^ 2)) * q11EdgeS000G035082P04AtanH1)) = q11EdgeS000G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082P04AtanDown ^ 2) 0 5 q11EdgeS000G035082P04AtanH1 q11EdgeS000G035082P04AtanH0 q11EdgeS000G035082P04AtanH1_exact hBridge33
theorem q11EdgeS000G035082P04AtanP0_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ed9804906aa1401b : q11EdgeS000G035082P04AtanP1 = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP1_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP1 = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed9804906aa1401b
  have hBridge2 : q11EdgeS000G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP0 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1715306107071899647881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1715306107071899647881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP0 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 0 q11EdgeS000G035082P04AtanP0 q11EdgeS000G035082P04AtanP1 q11EdgeS000G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1bf5a3a243579f4 : q11EdgeS000G035082P04AtanP2 = N3.frac (2942275040958155259208027377899411787790161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP2_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP2 = N3.frac (2942275040958155259208027377899411787790161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1bf5a3a243579f4
  have hBridge2 : q11EdgeS000G035082P04AtanP1 = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed9804906aa1401b
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1715306107071899647881 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2942275040958155259208027377899411787790161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP1 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (2942275040958155259208027377899411787790161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2942275040958155259208027377899411787790161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2942275040958155259208027377899411787790161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP1 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 1 q11EdgeS000G035082P04AtanP1 q11EdgeS000G035082P04AtanP2 q11EdgeS000G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59900366ebe1376e : q11EdgeS000G035082P04AtanP3 = N3.frac (5046902346440747386987643560726443322703826626792360271016298841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP3_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP3 = N3.frac (5046902346440747386987643560726443322703826626792360271016298841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59900366ebe1376e
  have hBridge2 : q11EdgeS000G035082P04AtanP2 = N3.frac (2942275040958155259208027377899411787790161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1bf5a3a243579f4
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2942275040958155259208027377899411787790161 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5046902346440747386987643560726443322703826626792360271016298841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP2 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (5046902346440747386987643560726443322703826626792360271016298841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5046902346440747386987643560726443322703826626792360271016298841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5046902346440747386987643560726443322703826626792360271016298841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP2 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 2 q11EdgeS000G035082P04AtanP2 q11EdgeS000G035082P04AtanP3 q11EdgeS000G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_753e90571dc4e60b : q11EdgeS000G035082P04AtanP4 = N3.frac (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP4_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP4 = N3.frac (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_753e90571dc4e60b
  have hBridge2 : q11EdgeS000G035082P04AtanP3 = N3.frac (5046902346440747386987643560726443322703826626792360271016298841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59900366ebe1376e
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5046902346440747386987643560726443322703826626792360271016298841 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP3 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP3 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 3 q11EdgeS000G035082P04AtanP3 q11EdgeS000G035082P04AtanP4 q11EdgeS000G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_872757135577050b : q11EdgeS000G035082P04AtanP5 = N3.frac (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP5_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP5 = N3.frac (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_872757135577050b
  have hBridge2 : q11EdgeS000G035082P04AtanP4 = N3.frac (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_753e90571dc4e60b
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8656982416645314208143079744008176001137413880674054181136075202491287603679768405921 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP4 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP4 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 4 q11EdgeS000G035082P04AtanP4 q11EdgeS000G035082P04AtanP5 q11EdgeS000G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5eb034520b99c471 : q11EdgeS000G035082P04AtanP6 = N3.frac (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanP6_exact : (q11EdgeS000G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G035082P04AtanP6 = N3.frac (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5eb034520b99c471
  have hBridge2 : q11EdgeS000G035082P04AtanP5 = N3.frac (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_872757135577050b
  have hBridge3 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41416254141 : Int) * (41416254141 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1715306107071899647881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082P04AtanDown ^ 2) = (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanDown) := pow_two q11EdgeS000G035082P04AtanDown
  have hBridge10 : (q11EdgeS000G035082P04AtanDown ^ 2) = N3.frac (1715306107071899647881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14849374808085759901630500339519314729142936449773629126867020239400966840490761771696821887816348575503401 : Int) * (1715306107071899647881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082P04AtanP5 * (q11EdgeS000G035082P04AtanDown ^ 2)) = N3.frac (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082P04AtanP5 * (q11EdgeS000G035082P04AtanDown ^ 2)) = q11EdgeS000G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082P04AtanDown ^ 2) 5 q11EdgeS000G035082P04AtanP5 q11EdgeS000G035082P04AtanP6 q11EdgeS000G035082P04AtanP5_exact hBridge19
def q11EdgeS000G035082P04AtanSeries : QI := ⟨((646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Rat) / (5005 * 2 ^ 520)), ((646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P04AtanShifted : QI := ⟨((646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Rat) / (5005 * 2 ^ 520)), ((646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082P04AtanPositive : QI := ⟨((502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G035082P04AtanValue : QI := ⟨((1685712143443 : Rat) / 1099511627776), ((1685712143445 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_08fc8b68e42bc48d : q11EdgeS000G035082P04AtanSeries.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c99a46b297ac5c66 : q11EdgeS000G035082P04AtanSeries.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanSeries_exact : atser q11EdgeS000G035082P04AtanRatio = q11EdgeS000G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082P04AtanRatio q11EdgeS000G035082P04AtanDown q11EdgeS000G035082P04AtanUp q11EdgeS000G035082P04AtanH0 q11EdgeS000G035082P04AtanP6 q11EdgeS000G035082P04AtanSeries
    q11EdgeS000G035082P04AtanDown_exact q11EdgeS000G035082P04AtanUp_exact q11EdgeS000G035082P04AtanH0_exact q11EdgeS000G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04AtanDown = N3.frac (41416254141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082P04AtanUp = N3.frac (20708127071) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G035082P04AtanH0 = N3.frac (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbe72b23767241bf
  have hBridge7 : q11EdgeS000G035082P04AtanP6 = N3.frac (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5eb034520b99c471
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41416254141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41416254141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (41416254141 : Int) * (993696406090299935605644481321787105512921152923703385559792424133544993711615062992903504396400305548517197539085760052837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (41155182893634202327959306592517262362219924628782824599246472589121361182818496312477815617570825860167440658987875619142442780048017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) = N3.frac (41155182893634202327959306592517262362219924628782824599246472589121361182818496312477815617570825860167440658987875619142442780048017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41416254141 : Int) * (25471223294509121758956874578420596171535219446033398828525161769918304675122928382275941201281108811622503481143757474217943281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) = N3.frac (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat)) = N3.frac (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((41155182893634202327959306592517262362219924628782824599246472589121361182818496312477815617570825860167440658987875619142442780048017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) - ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat))) = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((41155182893634202327959306592517262362219924628782824599246472589121361182818496312477815617570825860167440658987875619142442780048017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1054922657247549076611670860598929645429034278709124480256209780076073875232759642296482380782231237324432098729707060907878594148219376621 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (646796321743997022829113657124717711579361243753421914622127050697854667039794485583535745663327043107825127970890888536396555466755477210262488289049363887981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) + ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat))) = N3.frac (646796321743997022829113657124717711579361243753421914622127050697854667039794485583535745663327043107825127970890888536396555466755477210262488289049363887981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20708127071 : Int) * 1099511627776 - (41416254141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082P04AtanUp - q11EdgeS000G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((646796321743997022829113657124717711579361243753421914622127050697854667039794485583535745663327043107825127970890888536396555466755477210262488289049363887981 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) + ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P04AtanUp - q11EdgeS000G035082P04AtanDown)) = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082P04AtanSeries.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08fc8b68e42bc48d
  have hBridge52 : q11EdgeS000G035082P04AtanSeries.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c99a46b297ac5c66
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) - ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat))) = q11EdgeS000G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanH0) + ((q11EdgeS000G035082P04AtanDown * q11EdgeS000G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G035082P04AtanUp - q11EdgeS000G035082P04AtanDown)) = q11EdgeS000G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9dc801abb016d550 : q11EdgeS000G035082P04AtanShifted.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e1f41122a970c3d : q11EdgeS000G035082P04AtanShifted.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanShifted_exact : atanS q11EdgeS000G035082P04AtanReduced = q11EdgeS000G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082P04AtanReduced q11EdgeS000G035082P04AtanRatio q11EdgeS000G035082P04AtanIndex q11EdgeS000G035082P04AtanSeries q11EdgeS000G035082P04AtanShifted
    q11EdgeS000G035082P04AtanIndex_exact q11EdgeS000G035082P04AtanRatio_exact q11EdgeS000G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04AtanSeries.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08fc8b68e42bc48d
  have hBridge5 : q11EdgeS000G035082P04AtanSeries.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c99a46b297ac5c66
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082P04AtanSeries.lo) = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082P04AtanSeries.hi) = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082P04AtanShifted.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dc801abb016d550
  have hBridge17 : q11EdgeS000G035082P04AtanShifted.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1f41122a970c3d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082P04AtanSeries.lo) = q11EdgeS000G035082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082P04AtanSeries.hi) = q11EdgeS000G035082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c5f858435b9a98f : q11EdgeS000G035082P04AtanPositive.lo = N3.frac (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c255275e35c8c41 : q11EdgeS000G035082P04AtanPositive.hi = N3.frac (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082P04AtanPositive_exact : atanP q11EdgeS000G035082P04AtanMagnitude = q11EdgeS000G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082P04AtanMagnitude q11EdgeS000G035082P04AtanReduced q11EdgeS000G035082P04AtanShifted q11EdgeS000G035082P04AtanPositive
    q11EdgeS000G035082P04AtanReduced_exact q11EdgeS000G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04AtanMagnitude = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (82786614317108622379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79668219412108622378 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082P04AtanShifted.lo = N3.frac (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dc801abb016d550
  have hBridge24 : q11EdgeS000G035082P04AtanShifted.hi = N3.frac (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1f41122a970c3d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (646796321759621374323445198242782605714476041113693648326165231307904747622719471136328672592029175153657905286545822326659195614347194328537326157007346218861 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P04AtanShifted.hi) = N3.frac (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (646796321743997022016823211044104922588374681092246087641770656091828817242512954924958861734102118539533694768572835796583839444881040311195970794920443889811 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P04AtanShifted.lo) = N3.frac (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082P04AtanPositive.lo = N3.frac (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5f858435b9a98f
  have hBridge46 : q11EdgeS000G035082P04AtanPositive.hi = N3.frac (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c255275e35c8c41
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082P04AtanShifted.hi) = q11EdgeS000G035082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082P04AtanShifted.lo) = q11EdgeS000G035082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082P04AtanValue_exact : atanI q11EdgeS000G035082P04AtanArgument = q11EdgeS000G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082P04AtanArgument q11EdgeS000G035082P04AtanMagnitude q11EdgeS000G035082P04AtanPositive q11EdgeS000G035082P04AtanValue
    q11EdgeS000G035082P04AtanMagnitude_exact q11EdgeS000G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04AtanArgument = N3.frac (82786614317108622379) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (82786614317108622379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82786614317108622379 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082P04AtanPositive.lo = N3.frac (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5f858435b9a98f
  have hBridge10 : q11EdgeS000G035082P04AtanPositive.hi = N3.frac (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c255275e35c8c41
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1685712143443 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86653705453034268439806646040156739241958355453430015496257909884788798905111648064883243093506355758537372747165823372826291115835925273599331424865253368901416527748661248 rfl
  have hInt13 : (502360516498958477273564547931121904738324663486462901197437509595997109565860540518506914454195887710448403352941588639795668576070818726813330147318130749029031185426812423 : Int) * 1099511627776 < ((1685712143443 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241012694397369532748513642612285935894927513355480769931019556061634194114996274878932093148316650372266384334002939735196356264407202571038854186831284231098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G035082P04AtanPositive.lo) = N3.frac (1685712143443) 1099511627776 := root129_rdn_cert (1685712143443 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1685712143445 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86653724289364687563395194297750876299527570779940478272508559319016896015849708225166076451665403705612361344031326297548248440679967960693777340366381247319828135344603135 rfl
  have hInt17 : (502360516499256488145309042711110421301450510230427163078607370138468404718815686168310627679373466216275501017235820753619154451500965101583129269879268078793489508504826361 : Int) * 1099511627776 ≤ (1685712143445 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241012675561039113624925094354691798837358298028970307154768906627406097004258214718649259790157602425191395737137436810474398939563159883944408271330156352680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G035082P04AtanPositive.hi) = N3.frac (1685712143445) 1099511627776 := root129_rup_cert (1685712143445 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082P04AtanValue.lo = N3.frac (1685712143443) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082P04AtanValue.hi = N3.frac (1685712143445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685712143443 : Int) * 1099511627776 = (1685712143443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082P04AtanPositive.lo) = q11EdgeS000G035082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685712143445 : Int) * 1099511627776 = (1685712143445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082P04AtanPositive.hi) = q11EdgeS000G035082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082P04 : EV := ⟨⟨((-796857233987 : Rat) / 1099511627776), ((-49803577045 : Rat) / 68719476736)⟩, ⟨((1108771377403 : Rat) / 2199023255552), ((1108771378933 : Rat) / 2199023255552)⟩, ⟨((1685712143443 : Rat) / 1099511627776), ((1685712143445 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082P04AtU_exact : edge q11EdgeS000G035082P04U q11EdgeS000G035082Y = q11EdgeS000G035082P04 := by
  refine q11Edge082_exact q11EdgeS000G035082P04U q11EdgeS000G035082Y q11EdgeS000G035082P04LogArgument q11EdgeS000G035082P04AtanArgument q11EdgeS000G035082P04LogValue q11EdgeS000G035082P04AtanValue q11EdgeS000G035082P04
    q11EdgeS000G035082P04LogArgument_exact q11EdgeS000G035082P04AtanArgument_exact q11EdgeS000G035082P04LogValue_exact q11EdgeS000G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082P04U = N3.frac (82786614317108622379) (50037086961665605000) := rfl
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
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (82786614317108622379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82786614317108622379 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082P04LogValue.lo = N3.frac (1108771377403) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082P04LogValue.hi = N3.frac (1108771378933) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108771377403 : Int) * (2199023255552 : Int) = (1108771377403 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) = N3.frac (1108771377403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108771378933 : Int) * (2199023255552 : Int) = (1108771378933 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) = N3.frac (1108771378933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082P04AtanValue.lo = N3.frac (1685712143443) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082P04AtanValue.hi = N3.frac (1685712143445) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108771377403 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090251878149 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090251878149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (82786614317108622379 : Int) * (-1090251878149 : Int) * (110032717868780430931483688960000 : Int) = (-90258261744824568611946762496471 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90258261744824568611946762496471) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1685712143443 : Int) * (171926121669969423330443264 : Int) = (16427237998154001118484375 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.lo) = N3.frac (16427237998154001118484375) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90258261744824568611946762496471 : Int) * 171926121669969423330443264 + (16427237998154001118484375 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-79744829426006007896116762496471 : Int) * 110032717868780430931483688960000 * 171926121669969423330443264 := rfl
  have hBridge57 : ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.lo)) = N3.frac (-79744829426006007896116762496471) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108771378933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090251876619 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090251876619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (82786614317108622379 : Int) * (-1090251876619 : Int) * (110032717868780430931483688960000 : Int) = (-90258261618161048706770570256601 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (-90258261618161048706770570256601) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1685712143445 : Int) * (171926121669969423330443264 : Int) = (16427237998173491086640625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.hi) = N3.frac (16427237998173491086640625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90258261618161048706770570256601 : Int) * 171926121669969423330443264 + (16427237998173491086640625 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (-79744829299330014411320570256601 : Int) * 110032717868780430931483688960000 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.hi)) = N3.frac (-79744829299330014411320570256601) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-796857233987 : Int) * 110032717868780430931483688960000 ≤ (-79744829426006007896116762496471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80994324881139656818630017941504 rfl
  have hInt80 : (-79744829426006007896116762496471 : Int) * 1099511627776 < ((-796857233987 : Int)+1) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29038392987640774112853671018495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.lo))) = N3.frac (-796857233987) 1099511627776 := root129_rdn_cert (-796857233987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-796857232720 : Int)-1) * 110032717868780430931483688960000 < (-79744829299330014411320570256601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61301299615346134826362941210623 rfl
  have hInt84 : (-79744829299330014411320570256601 : Int) * 1099511627776 ≤ (-796857232720 : Int) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48731418253434296105120747749376 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.hi))) = N3.frac (-796857232720) 1099511627776 := root129_rup_cert (-796857232720 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082P04.g.lo = N3.frac (-796857233987) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-796857233987 : Int) * 1099511627776 = (-796857233987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.lo))) = q11EdgeS000G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082P04.g.hi = N3.frac (-49803577045) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-796857232720 : Int) * 68719476736 = (-49803577045 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082P04AtanValue.hi))) = q11EdgeS000G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082P04.l.lo = N3.frac (1108771377403) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108771377403 : Int) * 2199023255552 = (1108771377403 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.lo) = q11EdgeS000G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082P04.l.hi = N3.frac (1108771378933) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108771378933 : Int) * 2199023255552 = (1108771378933 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082P04LogValue.hi) = q11EdgeS000G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082P04.a.lo = N3.frac (1685712143443) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685712143443 : Int) * 1099511627776 = (1685712143443 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082P04AtanValue.lo = q11EdgeS000G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082P04.a.hi = N3.frac (1685712143445) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685712143445 : Int) * 1099511627776 = (1685712143445 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082P04AtanValue.hi = q11EdgeS000G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082P04_exact : edge (q11EdgeS000G035082X - pinnedEdge 4) q11EdgeS000G035082Y = q11EdgeS000G035082P04 := by
  rw [q11EdgeS000G035082P04U_exact]
  exact q11EdgeS000G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
